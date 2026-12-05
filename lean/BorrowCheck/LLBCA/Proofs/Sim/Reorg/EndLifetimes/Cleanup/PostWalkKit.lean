module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RVis537
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ArlNotIfnh
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterAnchPhase
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkChain
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkP3D
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkMeasureArl
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldResFlip
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ActReCheck
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PendingQ
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.O1Class239
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkNamed312
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkBuried318
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ArlDescent329
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArb346
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigForget390
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RaiseDRProd396
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RaiseDRLeaf465
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RLiveRaise479
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RaiseDRArb480
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.EscWrap404
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkDesc404
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DeadGood403
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbXF431
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbC5431
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbStuck434
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.EscSite438
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkDescX469
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.VmlAtRes496
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.SiteRes499
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.OutDRNS465
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.FFNormHide603
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinRun447
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigCov466
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigCovKit471
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ERoute504
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RfImg519
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Shield540
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ArbLeafA543
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Top1544
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.LowGood559
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.VisLow559
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbC5W547
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbNest566
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.CrossFree549
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ShieldBVis554
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.RaiseVis554
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkFF605
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.LeafCF612

/-!
# The post-phase walk with leaves and chains: the walk's kit (designs R27.36 §2.6, R27.37 §3)

The walk `Env.PostWalkStep`, its triggers and `Done` (`Env.WrapDoneRW_m140D`,
`Env.walkTrig_iff_m140D`), the premises of a walk state (`Env.ProgressPremises`) and the carries of
the End-exit kit (`Env.WalkStable`, `Env.ExitKitRest.walkStable`). Round m625A
(`reports/bc3-wA-m625.md`): the walk is built by RC-W (`Cleanup/PostWalkRC625.lean`,
`Env.postPhaseWalk_kit_m625A`); the former trigger-driven dispatch (`Env.postWalk_progress_m7w3`,
`Env.postWalk_progressArb_m332A`, `Env.postPhaseWalk_walk`, `Env.postPhaseWalk_kit`), its open cases
(the six rows of `Env.ProgressOpen` and `Env.ProgressOpen.residue_TODO`) and the lemmas only they read
are deleted. Round 40: the old pipeline (`Env.postPhaseWrap_kit`, `Env.postWrapWalk_progress_TODO`,
`Env.PostWrapStep`) is deleted.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m45, w3): **`P` is `P₀` with some steps into hidden shared loans of `v`
    removed**: the coordinates of a path of `v` after the closing drop of the dead hidden shared
    loans (`Value.dropDeadHidden`, `DropCorr`), which erases such loans and keeps the rest; round
    m47: and with some `deref` steps of borrows made cyclic turned into `cycle` steps. -/
inductive Value.HiddenShrErase_m45w3 : Value → PathElems → PathElems → Prop
  | nil {v : Value} : Value.HiddenShrErase_m45w3 v [] []
  | keep {v c : Value} {e : PathElem} {P₀ P : PathElems} :
      v.childAt e = some c → Value.HiddenShrErase_m45w3 c P₀ P →
      Value.HiddenShrErase_m45w3 v (e :: P₀) (e :: P)
  | erase {ℓ : LoanId} {α : Option Lifetime} {w : Value} {P₀ P : PathElems} :
      Value.HiddenShrErase_m45w3 w P₀ P →
      Value.HiddenShrErase_m45w3 (.shrLoan false ℓ α w) (.loan :: P₀) P
  /-- Round m47: a borrow made cyclic (ReorgEnd-MutableBorrow-Cyclic) keeps its content behind
      its `cycle` edge instead of its `deref` edge. -/
  | cycleSwap {v c : Value} {P₀ P : PathElems} :
      v.childAt .deref = some c → Value.HiddenShrErase_m45w3 c P₀ P →
      Value.HiddenShrErase_m45w3 v (.deref :: P₀) (.cycle :: P)

/-- Proof-only (round m48, w3): **a slot node keyed by `κ`**: a mutable or virtual mutable loan of
    initial lifetime `κ`; a reserved loan of reservation or borrow lifetime `κ` (ReservedBorrow-
    Activate turns it into a mutable loan of its borrow lifetime, given back later); a cyclic
    reserved loan of borrow lifetime `κ` (CyclicReservedBorrow likewise); a reserved borrow of
    reservation lifetime `κ` (its activation lands the borrowed content at its place). -/
def Value.SlotHead_m48w3 (n : Value) (κ : Lifetime) : Prop :=
  n.LoanAt [] κ ∨
    (∃ (res : Bool) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
      (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty), n = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs ∧ (κ = α₀ ∨ κ = β₀)) ∨
    (∃ (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (β : Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty) (v_c : Value), n = .cyclicResLoan vis ℓ Α_c κ β τ_f τs v_c) ∨
    ∃ (res : Bool) (ℓ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty) (β₀ : Lifetime)
      (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty),
      n = .resBorrow res ℓ κ α τ_p τs β₀ β τ_f_0 τ_f

/-- Proof-only (round m47–m48, w3; m41 option (b), atk-hrb K4): **a slot node at `P`** of `r`
    (`Value.SlotHead_m48w3`): the places of a landing slot. -/
def Value.SlotLoanAt_m47w3 (r : Value) (P : PathElems) (κ : Lifetime) : Prop :=
  ∃ n, Read r P n ∧ n.SlotHead_m48w3 κ

/-- Proof-only (round m374A, correction C3 of `reports/bc3-wI-m370.md`): **the identifier of a
    hidden shared loan** (`none` at every other node). -/
def Value.hidShrId_m374A : Value → Option LoanId
  | .shrLoan false ℓ _ _ => some ℓ
  | _ => none

/-- Proof-only (round m374A, correction C3 of `reports/bc3-wI-m370.md` cp. 2, adopted by
    `reports/bc3-wC-m373.md`): **coordinates faithful to the closing drop**. `P` (in `v`, the value
    of a walk state) is the image of `P₀` (in `v₀`, the value at the End's entry): both values are
    walked IN STEP; a hidden shared loan `SL(false, ℓ)` of `v₀` is KEPT (both step `loan`) only
    where the node of `v` is a hidden shared loan with the SAME identifier, ERASED (`v₀` steps
    `loan`, `v` stays) only where it is not; elsewhere both step the same edge (`deref` ↦ `cycle`
    for a borrow made cyclic). With the uniqueness of loan identifiers the decision is exactly the
    closing drop's. It is load-bearing that no step between the End's entry and the walk un-hides a
    hidden shared loan or creates one above an untouched place (`reports/bc3-wC-m373.md` A6,
    `unhide_spurious`): an un-hidden `SL(true, ℓ)` would read as an erase. -/
inductive Value.DropFaithful_m374A : Value → Value → PathElems → PathElems → Prop
  | nil {v₀ v : Value} : Value.DropFaithful_m374A v₀ v [] []
  | keep {v₀ v c₀ c : Value} {e : PathElem} {P₀ P : PathElems} :
      v₀.childAt e = some c₀ → v.childAt e = some c →
      (∀ ℓ, Value.hidShrId_m374A v₀ = some ℓ → Value.hidShrId_m374A v = some ℓ) →
      Value.DropFaithful_m374A c₀ c P₀ P → Value.DropFaithful_m374A v₀ v (e :: P₀) (e :: P)
  | erase {ℓ : LoanId} {α : Option Lifetime} {w v : Value} {P₀ P : PathElems} :
      Value.hidShrId_m374A v ≠ some ℓ → Value.DropFaithful_m374A w v P₀ P →
      Value.DropFaithful_m374A (.shrLoan false ℓ α w) v (.loan :: P₀) P
  | cycleSwap {v₀ v c₀ c : Value} {P₀ P : PathElems} :
      v₀.childAt .deref = some c₀ → v.childAt .cycle = some c →
      Value.DropFaithful_m374A c₀ c P₀ P → Value.DropFaithful_m374A v₀ v (.deref :: P₀) (.cycle :: P)

/-- Only a cyclic mutable borrow has a `cycle` child, and it has no `deref` child. -/
theorem Value.childAt_deref_of_cycle_m374A {v c : Value} (h : v.childAt .cycle = some c) :
    v.childAt .deref = none := by
  cases v with
  | cyclicMutBorrow => simp [Value.childAt]
  | _ => simp [Value.childAt] at h

/-- C3's coordinates are drop-robust coordinates of round m45 (forget `v`). -/
theorem Value.DropFaithful_m374A.toHSE {v₀ v : Value} {P₀ P : PathElems}
    (h : Value.DropFaithful_m374A v₀ v P₀ P) : Value.HiddenShrErase_m45w3 v₀ P₀ P := by
  induction h with
  | nil => exact .nil
  | keep hc _ _ _ ih => exact .keep hc ih
  | erase _ _ ih => exact .erase ih
  | cycleSwap hc _ _ ih => exact .cycleSwap hc ih

/-- Both ends of C3's coordinates are readable. -/
theorem Value.DropFaithful_m374A.reads {v₀ v : Value} {P₀ P : PathElems}
    (h : Value.DropFaithful_m374A v₀ v P₀ P) : (∃ n₀, Read v₀ P₀ n₀) ∧ ∃ n, Read v P n := by
  induction h with
  | nil => exact ⟨⟨_, .base rfl rfl⟩, ⟨_, .base rfl rfl⟩⟩
  | keep hc₀ hc _ _ ih =>
      obtain ⟨⟨n₀, h₀⟩, ⟨n, h₁⟩⟩ := ih
      exact ⟨⟨n₀, Read.cons_iff.mpr ⟨_, hc₀, h₀⟩⟩, ⟨n, Read.cons_iff.mpr ⟨_, hc, h₁⟩⟩⟩
  | erase _ _ ih =>
      obtain ⟨⟨n₀, h₀⟩, h₁⟩ := ih
      exact ⟨⟨n₀, Read.cons_iff.mpr ⟨_, rfl, h₀⟩⟩, h₁⟩
  | cycleSwap hc₀ hc _ ih =>
      obtain ⟨⟨n₀, h₀⟩, ⟨n, h₁⟩⟩ := ih
      exact ⟨⟨n₀, Read.cons_iff.mpr ⟨_, hc₀, h₀⟩⟩, ⟨n, Read.cons_iff.mpr ⟨_, hc, h₁⟩⟩⟩

/-- **C3 coordinates of a value with ITSELF are the identity** (m370I): at a hidden shared loan
    the node of the walk-state value is the same loan, so C3 never erases it. -/
theorem Value.DropFaithful_m374A.self {v₀ v : Value} {P₀ P : PathElems}
    (h : Value.DropFaithful_m374A v₀ v P₀ P) : v = v₀ → P = P₀ := by
  induction h with
  | nil => intro _; rfl
  | keep hc₀ hc _ _ ih =>
      intro hv
      subst hv
      rw [hc₀] at hc
      cases hc
      rw [ih rfl]
  | erase hne _ _ =>
      intro hv
      subst hv
      exact absurd rfl hne
  | cycleSwap hc₀ hc _ _ =>
      intro hv
      subst hv
      rw [Value.childAt_deref_of_cycle_m374A hc] at hc₀
      cases hc₀

/-- Proof-only (round m374A): **`v'` agrees with `v` along `P`** for C3's coordinates: every node
    of `v` at a strict prefix of `P` has a node of `v'` at the same place with the same
    hidden-shared-loan identifier; at the end of `P` the node of `v'` has the same identifier or
    none (C3 reads the end node only to decide an erase). -/
def Value.SkelAgree_m374A (v v' : Value) (P : PathElems) : Prop :=
  (∀ (Z : PathElems) (n : Value), Z <+: P → Z ≠ P → Read v Z n →
    ∃ n', Read v' Z n' ∧ Value.hidShrId_m374A n' = Value.hidShrId_m374A n) ∧
  ∀ n, Read v P n → ∃ n', Read v' P n' ∧
    (Value.hidShrId_m374A n' = Value.hidShrId_m374A n ∨ Value.hidShrId_m374A n' = none)

/-- Full agreement along `P` (the end node included) is agreement. -/
theorem Value.SkelAgree_m374A.ofFull {v v' : Value} {P : PathElems}
    (h : ∀ (Z : PathElems) (n : Value), Z <+: P → Read v Z n →
      ∃ n', Read v' Z n' ∧ Value.hidShrId_m374A n' = Value.hidShrId_m374A n) :
    Value.SkelAgree_m374A v v' P :=
  ⟨fun Z n hZ _ hr => h Z n hZ hr, fun n hr =>
    let ⟨n', hr', he⟩ := h P n (List.prefix_refl P) hr
    ⟨n', hr', .inl he⟩⟩

theorem Value.SkelAgree_m374A.child {v v' c c' : Value} {e : PathElem} {P : PathElems}
    (h : Value.SkelAgree_m374A v v' (e :: P)) (hc : v.childAt e = some c)
    (hc' : v'.childAt e = some c') : Value.SkelAgree_m374A c c' P := by
  have back : ∀ {Z : PathElems} {n' : Value}, Read v' (e :: Z) n' → Read c' Z n' := by
    intro Z n' hr'
    obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr'
    rw [hc'] at hd
    cases hd
    exact hdr
  refine ⟨fun Z n hZ hne hr => ?_, fun n hr => ?_⟩
  · obtain ⟨n', hr', hn'⟩ := h.1 (e :: Z) n (List.cons_prefix_cons.mpr ⟨rfl, hZ⟩)
      (fun he => hne (List.cons.inj he).2) (Read.cons_iff.mpr ⟨_, hc, hr⟩)
    exact ⟨n', back hr', hn'⟩
  · obtain ⟨n', hr', hn'⟩ := h.2 n (Read.cons_iff.mpr ⟨_, hc, hr⟩)
    exact ⟨n', back hr', hn'⟩

/-- The root of a nonempty agreement. -/
theorem Value.SkelAgree_m374A.root {v v' : Value} {P : PathElems}
    (h : Value.SkelAgree_m374A v v' P) :
    Value.hidShrId_m374A v' = Value.hidShrId_m374A v ∨
      (P = [] ∧ Value.hidShrId_m374A v' = none) := by
  cases P with
  | nil =>
      obtain ⟨n', hr', hn'⟩ := h.2 v (.base rfl rfl)
      obtain rfl := Read.det hr' (.base rfl rfl)
      rcases hn' with h' | h'
      · exact .inl h'
      · exact .inr ⟨rfl, h'⟩
  | cons e P =>
      obtain ⟨n', hr', hn'⟩ := h.1 [] v List.nil_prefix (by simp) (.base rfl rfl)
      obtain rfl := Read.det hr' (.base rfl rfl)
      exact .inl hn'

/-- A child of `v` on the path has a child of `v'` at the same edge. -/
theorem Value.SkelAgree_m374A.childAt {v v' c : Value} {e : PathElem} {P : PathElems}
    (h : Value.SkelAgree_m374A v v' (e :: P)) (hc : v.childAt e = some c) :
    ∃ c', v'.childAt e = some c' := by
  have hr : Read v [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
  have hr' : ∃ n', Read v' [e] n' := by
    cases P with
    | nil => exact (h.2 c hr).imp fun _ h' => h'.1
    | cons e' P =>
        exact (h.1 [e] c (List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩) (by simp) hr).imp
          fun _ h' => h'.1
  obtain ⟨n', hr'⟩ := hr'
  obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hr'
  exact ⟨c', hc'⟩

/-- **C3's coordinates only see the skeleton of the walk-state value along the path** (m370I's
    `Value.DropFaithful.congr`, at the relaxed agreement). -/
theorem Value.DropFaithful_m374A.congr {v₀ v : Value} {P₀ P : PathElems}
    (h : Value.DropFaithful_m374A v₀ v P₀ P) : ∀ {v' : Value}, Value.SkelAgree_m374A v v' P →
      Value.DropFaithful_m374A v₀ v' P₀ P := by
  induction h with
  | nil => intro _ _; exact .nil
  | @keep v₀ v c₀ c e P₀ P hc₀ hc hk _ ih =>
      intro v' hs
      obtain ⟨c', hc'⟩ := hs.childAt hc
      have hroot : Value.hidShrId_m374A v' = Value.hidShrId_m374A v := by
        rcases hs.root with h' | ⟨h', -⟩
        · exact h'
        · cases h'
      exact .keep hc₀ hc' (fun ℓ hℓ => hroot.trans (hk ℓ hℓ)) (ih (hs.child hc hc'))
  | @erase ℓ α w v P₀ P hne _ ih =>
      intro v' hs
      refine .erase ?_ (ih hs)
      rcases hs.root with h' | ⟨-, h'⟩
      · rw [h']
        exact hne
      · rw [h']
        simp
  | @cycleSwap v₀ v c₀ c P₀ P hc₀ hc _ ih =>
      intro v' hs
      obtain ⟨c', hc'⟩ := hs.childAt hc
      exact .cycleSwap hc₀ hc' (ih (hs.child hc hc'))

/-- A value agrees with itself. -/
theorem Value.SkelAgree_m374A.refl (v : Value) (P : PathElems) : Value.SkelAgree_m374A v v P :=
  .ofFull fun _ n _ hr => ⟨n, hr, rfl⟩

/-- The identifier of a shared loan node does not depend on its content. -/
theorem Value.hidShrId_m374A_shrLoan (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) (w : Value) :
    (Value.shrLoan vis ℓ α w).hidShrId_m374A = if vis then none else some ℓ := by
  cases vis with
  | true => rfl
  | false => rfl

/-- Writing strictly below a node keeps its hidden-shared-loan identifier. -/
theorem Write.hidShrId_cons_m374A {y₀ n y : Value} {Z : PathElems} (hw : Write y₀ Z n y)
    (hZ : Z ≠ []) : Value.hidShrId_m374A y = Value.hidShrId_m374A y₀ := by
  cases hw with
  | base hP => exact absurd hP hZ
  | shrLoan hv _ hout _ =>
      subst hv hout
      simp only [Value.hidShrId_m374A_shrLoan]
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | bot | activatedResBorrow | deadMutBorrow | deadShrBorrow | resLoan
  | activatedResLoan | cyclicResLoan | ifThenElse | fieldTuple | fieldAdt =>
      subst_vars
      rfl

/-- **A write keeps the skeleton of every path not strictly below it** (round m374A): the nodes
    strictly above the written place keep their identifiers; at the written place itself (the end
    of the path) the new node has the old identifier or none (`hend`). -/
theorem Write.skelAgree_m374A {root out nd old : Value} {W P : PathElems}
    (hw : Write root W nd out) (hr : Read root W old)
    (hP : ∀ (e : PathElem) (S : PathElems), P ≠ W ++ e :: S)
    (hend : P = W → Value.hidShrId_m374A nd = Value.hidShrId_m374A old ∨
      Value.hidShrId_m374A nd = none) :
    Value.SkelAgree_m374A root out P := by
  have hnb : ∀ Z : PathElems, Z <+: P → W <+: Z → Z = P ∧ P = W := by
    intro Z hZ hWZ
    obtain ⟨S, rfl⟩ := hWZ
    obtain ⟨T, rfl⟩ := hZ
    cases S with
    | nil =>
        cases T with
        | nil => exact ⟨by simp, by simp⟩
        | cons e T => exact absurd (by simp) (hP e T)
    | cons e S => exact absurd (by simp) (hP e (S ++ T))
  have off : ∀ (Z : PathElems) (n : Value), ¬ W <+: Z → Read root Z n →
      ∃ n', Read out Z n' ∧ Value.hidShrId_m374A n' = Value.hidShrId_m374A n := by
    intro Z n hWZ hrn
    obtain ⟨n', hrn', hk⟩ := Write.read_not_below_tuD hw hrn hWZ
    refine ⟨n', hrn', ?_⟩
    rcases hk with rfl | ⟨Zs, -, hZs, hwZ⟩
    · rfl
    · exact Write.hidShrId_cons_m374A hwZ hZs
  refine ⟨fun Z n hZ hne hrn => off Z n (fun hWZ => hne (hnb Z hZ hWZ).1) hrn, fun n hrn => ?_⟩
  by_cases hWP : W <+: P
  · obtain ⟨-, rfl⟩ := hnb P (List.prefix_refl P) hWP
    obtain rfl := Read.det hrn hr
    exact ⟨nd, hw.readback, hend rfl⟩
  · obtain ⟨n', hrn', he⟩ := off P n hWP hrn
    exact ⟨n', hrn', .inl he⟩

/-- Proof-only: **an outer landing slot of the phase** (design R27.37 §3): a mutable loan of
    initial lifetime `α₀` at `P₀` of a named binding outside the current frame of the End's entry
    `Ω₀`, gone at `Ω` (given back), at `Ω`'s coordinates `P`. Round m45 (w3, drop-robust,
    `reports/bc3-w3-m44.md` §2): `P` is `P₀` up to the steps into hidden shared loans of `Ω₀`
    (`Value.HiddenShrErase_m45w3`), which the phase's closing drop erases when they are dead (a
    mutable loan may lie inside a shared loan: crate SL). Round m47 (w3): the place may also be a
    reserved loan's or a reserved borrow's (`Value.SlotLoanAt_m47w3`): their activation lands there,
    or makes a mutable loan there that a later give-back lands on. Round m359B (correction C2 of
    `reports/bc3-wC-m358.md`): "gone at `Ω`" is **no slot head of `α₀` left at `P`**
    (`¬ r.SlotLoanAt_m47w3 P α₀`), not only "no mutable / virtual mutable loan of `α₀`"
    (`¬ r.LoanAt P α₀`): the latter is vacuous at an untouched reserved loan / cyclic reserved loan
    / reserved borrow, which made an outer two-phase reservation nobody gave back a landing slot
    (crate KRT: the walk's `Done` failed with no walk step left, row
    `Env.ProgressOpen.candidateT_m206C` read and false there). Every give-back / activation outcome
    leaves no slot head of `α₀` (ML given back; RL ↦ ML of the borrow lifetime / ARL; RB ↦ ARB;
    CRL activated), so the arrival points keep their slots. Round m374A (correction C3 of
    `reports/bc3-wI-m370.md`, adopted by `reports/bc3-wC-m373.md`): the coordinates are FAITHFUL
    to the closing drop (`Value.DropFaithful_m374A r₀ r P₀ P` in place of
    `Value.HiddenShrErase_m45w3 r₀ P₀ P`): a hidden shared loan of `Ω₀` is erased only where the
    walk-state value has no hidden shared loan of the same identifier. The drop-robust
    coordinates could erase a hidden shared loan the drop keeps, so at an UNTOUCHED binding (crate
    KRD of m370I, `SL(true){SL(false){RL(true, κ){fold{MB}}}}`) the shifted coordinate was a
    landing slot (row `Env.WalkOpen.slotBuried_m366A` false at a use); under C3 an untouched
    binding has no slot (`Env.LandingSlot.not_untouched_m374A`). No step between the End's entry
    and the walk un-hides a hidden shared loan or creates one above an untouched place
    (`reports/bc3-wC-m373.md` A6). -/
def Env.LandingSlot (Ω₀ Ω : Env) (i : Nat) (P : PathElems) (α₀ : Lifetime) : Prop :=
  Ω₀.curFrame.bindings.length ≤ i ∧ ∃ (x : String) (r₀ r : Value) (P₀ : PathElems),
    Ω₀.bindings[i]? = some (.named x, r₀) ∧ Ω.bindings[i]? = some (.named x, r) ∧
    r₀.SlotLoanAt_m47w3 P₀ α₀ ∧ Value.DropFaithful_m374A r₀ r P₀ P ∧ ¬ r.SlotLoanAt_m47w3 P α₀

/-- **No landing slot at an untouched binding** (round m374A, m370I's
    `Env.LandingSlotC3.not_untouched`): the coordinates are the identity and the slot head is still
    there. Covers crate KRD (m366A's degenerate shape) and crate KRT (m358C), at any state. -/
theorem Env.LandingSlot.not_untouched_m374A {Ω₀ Ω : Env} {i : Nat} {P : PathElems}
    {α₀ : Lifetime} {x : String} {r : Value} (h₀ : Ω₀.bindings[i]? = some (.named x, r))
    (h₁ : Ω.bindings[i]? = some (.named x, r)) : ¬ Env.LandingSlot Ω₀ Ω i P α₀ := by
  rintro ⟨-, x', r₀, r', P₀, hb₀, hb, hs, he, hn⟩
  rw [h₀] at hb₀
  rw [h₁] at hb
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₀)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  obtain rfl := he.self rfl
  exact hn hs

/-- Proof-only (round m47, w3): **`p` is at or below an arrival point** of `A` (arrival points
    are in `Ω₀`'s coordinates). -/
def Env.BelowArr_m47w3 (Ω₀ : Env) (A : Path → Prop) (p : Path) : Prop :=
  ∃ (a : Path) (b : BC.Binder) (r₀ : Value) (Q : PathElems), A a ∧ a.pos = p.pos ∧
    Ω₀.bindings[a.pos]? = some (b, r₀) ∧ Value.HiddenShrErase_m45w3 r₀ a.projs Q ∧
    Q <+: p.projs

/-- Proof-only (round m47, w3): **the new arrival point of a give-back** landing at `π`: the
    loan of `Ω₀` at the place corresponding to `π`. -/
def Env.ArrNew_m47w3 (Ω₀ : Env) (π : Path) (α₀ : Lifetime) (a : Path) : Prop :=
  a.pos = π.pos ∧ ∃ (b : BC.Binder) (r₀ : Value), Ω₀.bindings[π.pos]? = some (b, r₀) ∧
    r₀.SlotLoanAt_m47w3 a.projs α₀ ∧ Value.HiddenShrErase_m45w3 r₀ a.projs π.projs

/-- Proof-only (round m48, w3): **the arrival points of an End run in the run context `K`**: the
    slot nodes of `Ω₀` (`Env.ArrNew_m47w3`) keyed by a lifetime dead in `K`; every landing of the
    run in an outer frame is at or below one (`Call.Env.RunLandedM33.belowArr_m48w3`). -/
def Env.ArrK_m48w3 (K : BC.LftCtx) (Ω₀ : Env) (a : Path) : Prop :=
  ∃ (π : Path) (κ : Lifetime), BC.LftDead K (some κ) ∧ Env.ArrNew_m47w3 Ω₀ π κ a

/-- **A `deref` step turned into a `cycle` step** (the content of a borrow made cyclic). -/
theorem Value.HiddenShrErase_m45w3.swap_m47w3 {v : Value} {P₀ : PathElems} :
    ∀ {A X : PathElems}, Value.HiddenShrErase_m45w3 v P₀ (A ++ .deref :: X) →
      Value.HiddenShrErase_m45w3 v P₀ (A ++ .cycle :: X) := by
  intro A X h
  generalize hP : A ++ PathElem.deref :: X = P at h
  induction h generalizing A with
  | nil => simp at hP
  | @keep v c e P₀ P hc _ ih =>
      cases A with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact .cycleSwap hc (by assumption)
      | cons e' A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          exact .keep hc (ih hP)
  | erase _ ih => exact .erase (ih hP)
  | @cycleSwap v c P₀ P hc _ ih =>
      cases A with
      | nil =>
          simp at hP
      | cons e' A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          exact .cycleSwap hc (ih hP)

/-- The slot of `Ω₀`'s own coordinates (no erased step). -/
theorem Value.HiddenShrErase_m45w3.refl : ∀ (v : Value) {P : PathElems} {c : Value},
    Read v P c → Value.HiddenShrErase_m45w3 v P P
  | v, [], _, _ => .nil
  | v, e :: P, c, hr => by
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      exact .keep hd (Value.HiddenShrErase_m45w3.refl d hdr)

/-- Proof-only (round m49, w3): **the coordinates of the End run**: `P` is `P₀` with some `deref`
    steps of borrows made cyclic turned into `cycle` steps (`Value.HiddenShrErase_m45w3` without
    its `erase` steps, which only the closing drop makes). Unlike `Value.HiddenShrErase_m45w3`,
    it follows the nodes along `P` (only a cyclic mutable borrow has a `cycle` child, and it has
    no `deref` child), so the arrival points and the node-level companion use the same places of
    `Ω₀` (`Call.Value.SwapCoord_m49w3.dropLift_m49w3`). -/
inductive Value.SwapCoord_m49w3 : Value → PathElems → PathElems → Prop
  | nil {v : Value} : Value.SwapCoord_m49w3 v [] []
  | keep {v c : Value} {e : PathElem} {P₀ P : PathElems} :
      v.childAt e = some c → Value.SwapCoord_m49w3 c P₀ P →
      Value.SwapCoord_m49w3 v (e :: P₀) (e :: P)
  | cycleSwap {v c : Value} {P₀ P : PathElems} :
      v.childAt .deref = some c → Value.SwapCoord_m49w3 c P₀ P →
      Value.SwapCoord_m49w3 v (.deref :: P₀) (.cycle :: P)

theorem Value.SwapCoord_m49w3.toHSE {v : Value} {P₀ P : PathElems}
    (h : Value.SwapCoord_m49w3 v P₀ P) : Value.HiddenShrErase_m45w3 v P₀ P := by
  induction h with
  | nil => exact .nil
  | keep hc _ ih => exact .keep hc ih
  | cycleSwap hc _ ih => exact .cycleSwap hc ih

/-- **A `deref` step turned into a `cycle` step**, in the run's coordinates. -/
theorem Value.SwapCoord_m49w3.swap_m47w3 {v : Value} {P₀ : PathElems} :
    ∀ {A X : PathElems}, Value.SwapCoord_m49w3 v P₀ (A ++ .deref :: X) →
      Value.SwapCoord_m49w3 v P₀ (A ++ .cycle :: X) := by
  intro A X h
  generalize hP : A ++ PathElem.deref :: X = P at h
  induction h generalizing A with
  | nil => simp at hP
  | @keep v c e P₀ P hc _ ih =>
      cases A with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact .cycleSwap hc (by assumption)
      | cons e' A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          exact .keep hc (ih hP)
  | @cycleSwap v c P₀ P hc _ ih =>
      cases A with
      | nil =>
          simp at hP
      | cons e' A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          exact .cycleSwap hc (ih hP)

/-- The run's coordinates at the phase entry. -/
theorem Value.SwapCoord_m49w3.refl : ∀ (v : Value) {P : PathElems} {c : Value},
    Read v P c → Value.SwapCoord_m49w3 v P P
  | v, [], _, _ => .nil
  | v, e :: P, c, hr => by
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      exact .keep hd (Value.SwapCoord_m49w3.refl d hdr)

/-- Proof-only (round m49, w3): **`p` is at or below an arrival point** of `A`, in the run's
    coordinates (`Value.SwapCoord_m49w3`; the drop-robust `Env.BelowArr_m47w3` is its image
    through the closing drop). -/
def Env.BelowArrS_m49w3 (Ω₀ : Env) (A : Path → Prop) (p : Path) : Prop :=
  ∃ (a : Path) (b : BC.Binder) (r₀ : Value) (Q : PathElems), A a ∧ a.pos = p.pos ∧
    Ω₀.bindings[a.pos]? = some (b, r₀) ∧ Value.SwapCoord_m49w3 r₀ a.projs Q ∧
    Q <+: p.projs

/-- Proof-only: **the landing trigger** (design R27.37 §3): a live mutable borrow below an outer
    landing slot on a folded spine, outside the content of an activated reserved node (R-ARL), below
    no forgettability source. It subsumed the arrival trigger `Env.WrapArrivalTrigger` (argued,
    R27.37 §2.3; deleted in round m136D). -/
def Env.LandingTrigger (Ω₀ Ω : Env) : Prop :=
  ∃ (i : Nat) (P : PathElems) (α₀ : Lifetime) (S : PathElems) (x : String) (root : Value)
    (ℓ : LoanId) (a₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Env.LandingSlot Ω₀ Ω i P α₀ ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong P ∧ ¬ root.InArlArbContent P ∧
    Read root (P ++ S) (.mutBorrow ℓ a₀ (some a) τ_p_0 τ_p w) ∧ root.ForgetFreeAlong (P ++ S)

/-- Proof-only (round m141A, port of m140D's §3, `reports/bc3-wD-m140.md` Checkpoint 1; m138D
    part A): **the landing trigger restricted to IFNH subjects** — a live-viewed mutable borrow
    below an outer landing slot, inside a folded value not hiding some lifetime `β`. It is the
    exact need of the walk's only consumer of `¬ Env.LandingTrigger` (B8's release of the pending
    kill-steps, `Env.not_ifnh_of_noLandingTriggerI_m140D`), and it implies `Env.LandingTrigger`
    (`Env.LandingTriggerI_m140D.toOld`): the walk is done at `¬ Env.LandingTriggerI_m140D`. -/
def Env.LandingTriggerI_m140D (Ω₀ Ω : Env) : Prop :=
  ∃ (i : Nat) (P : PathElems) (α₀ : Lifetime) (S : PathElems) (ℓ : LoanId) (a₀ a : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) (β : Lifetime),
    Env.LandingSlot Ω₀ Ω i P α₀ ∧
    EnvRead Ω ⟨i, P ++ S⟩ (.mutBorrow ℓ a₀ (some a) τ_p_0 τ_p w) ∧
    Ω.InsideFoldedNotHiding ⟨i, P ++ S⟩ β

/-- Proof-only (round m141A, port of m140D's §7; documentation lemma): **`Env.CrossedUnburied`
    fails at an outer-frame anchor in the content of the borrow an activated reserved borrow
    holds** — the step's path crosses that borrow, which is in activated content. So
    `Env.PostWalkStepW` has no instance there, and the walkable part of (R)
    (`Env.FksV2RW_m140D`) is restricted to the current frame. -/
theorem Env.CrossedUnburied.not_outerArb_m140D {Ω : Env} {i : Nat} {root : Value}
    {P₁ P₂ : PathElems} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {ℓ : LoanId} {β₀ : Lifetime}
    {β' : Option Lifetime} {τ₀ τ₁ : BC.Ty} {F : Value}
    (hr : Read root P₁ (.activatedResBorrow α τ_p β τ_f (.mutBorrow ℓ β₀ β' τ₀ τ₁ F)))
    (hi : Ω.curFrame.bindings.length ≤ i)
    (h : Env.CrossedUnburied D Ω i root (P₁ ++ .loan :: .deref :: P₂)) : False := by
  have hrb : Read root (P₁ ++ [.loan]) (.mutBorrow ℓ β₀ β' τ₀ τ₁ F) :=
    hr.append (Read.cons_iff.mpr ⟨_, by simp [Value.childAt], .base rfl rfl⟩)
  exact (h (P₁ ++ [.loan]) P₂ ℓ β₀ β' τ₀ τ₁ F (by simp) hrb hi).2
    ⟨P₁, [], _, rfl, hr, .inl ⟨α, τ_p, β, τ_f, _, rfl⟩⟩

/-- Proof-only (round m41, w3): **the landing invariant of F-a1's pending positions** along the
    post-phase walk: at every depth, a live-viewed mutable borrow at a pending position is not
    inside a folded value not hiding its initial lifetime (released), or lies below an outer
    landing slot of the phase entry `Ω₀` (in `Ω`'s positions). At the walk's end it releases the
    pending kill-steps (`Env.not_ifnh_of_noLandingTrigger_m40w3`). Round m49 (w3): only at
    positions outside the current frame of the depth (the caller kill-steps' positions,
    `Call.Env.CallerKillStepsQ`). -/
def Env.PendingLandedInv_m41w3 (Ω₀ Ω : Env) (Pd : Nat → Path → Prop) : Prop :=
  ∀ (k : Nat) (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Pd k q → (Env.outFrames^[k] Ω).OutsideCurFrame q →
    EnvRead (Env.outFrames^[k] Ω) q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    ¬ (Env.outFrames^[k] Ω).InsideFoldedNotHiding q α₀ ∨
      ∃ (P S : PathElems) (α₁ : Lifetime), q.projs = P ++ S ∧
        Env.LandingSlot Ω₀ Ω (Call.Env.outOffset k Ω + q.pos) P α₁

/-! ### The lexicographic measure of a walk step (F6″ §9.3.5) -/

/-- The measures of a folded value with a rewritten field, from the field's. -/
theorem Value.counts_adt_set {T : String} {n : Nat} {h : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} (hk : k < vs.length) {f' : Value} :
    (f'.rlFreeCount ≤ vs[k].rlFreeCount →
      (Value.adt T n false h τs' (vs.set k f') ηs ζ φ).rlFreeCount ≤
        (Value.adt T n false h τs vs ηs ζ φ).rlFreeCount) ∧
    (f'.rlFreeCount < vs[k].rlFreeCount →
      (Value.adt T n false h τs' (vs.set k f') ηs ζ φ).rlFreeCount <
        (Value.adt T n false h τs vs ηs ζ φ).rlFreeCount) ∧
    (f'.openMbCount = vs[k].openMbCount →
      (Value.adt T n false h τs' (vs.set k f') ηs ζ φ).openMbCount =
        (Value.adt T n false h τs vs ηs ζ φ).openMbCount) := by
  have h₁ := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
  have h₂ := Values.rlFreeCount_set (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.openMbCount, Value.rlFreeCount]
  exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩

/-- **A raise adds no free live reservation; a de-reservation, and an ARL wrap of a holder of a
    live reservation, remove one and keep the open mutable borrows** (F6″ Q1-7; rounds 47–48:
    `Value.rlFreeCount` does not count the reservation an ARL holds). Every leaf write is along a
    loan spine (`Write.rlFreeCount_add`). -/
theorem Value.RaiseWrap.counts {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' c : Value} {P : PathElems} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    K'.rlFreeCount ≤ K.rlFreeCount ∧
      (lf.IsRes ∨ lf.IsArl →
        K'.openMbCount = K.openMbCount ∧ K'.rlFreeCount < K.rlFreeCount) := by
  induction h with
  | leafBot hk _ _ _ _ hP hrc hwP =>
      have h1 := hwP.rlFreeCount_add (.inr hP) hrc
      simp only [Value.rlFreeCount] at h1
      exact ⟨(Value.counts_adt_set hk).1 (by omega), fun hw => by
        rcases hw with hw | hw
        · exact hw.elim
        · exact hw.elim⟩
  | leafVml hk _ _ _ _ hP hrN hwP =>
      have h1 := hwP.rlFreeCount_add (.inr hP) hrN
      simp only [Value.rlFreeCount] at h1
      exact ⟨(Value.counts_adt_set hk).1 (by omega), fun hw => by
        rcases hw with hw | hw
        · exact hw.elim
        · exact hw.elim⟩
  | leafRes hk _ _ _ _ hP hrc hwP =>
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.rlFreeCount_add (.inr hP) hrc
      have h2 := hwP.openMbCount_add hrc hb hnv
      simp only [Value.rlFreeCount, Value.openMbCount] at h1 h2
      exact ⟨(Value.counts_adt_set hk).1 (by omega),
        fun _ => ⟨(Value.counts_adt_set hk).2.2 (by omega), (Value.counts_adt_set hk).2.1
          (by omega)⟩⟩
  | @leafArl _ _ _ _ _ _ _ _ _ _ _ _ hk _ N _ _ _ _ _ _ _ _ _ _ hP hrN hwP _ _ _ hN =>
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.rlFreeCount_add (.inr hP) hrN
      have h2 := hwP.openMbCount_add hrN hb hnv
      have h3 := Value.holdBit_le N
      have h4 := Value.holdBit_of_holds hN
      simp only [Value.rlFreeCount, Value.openMbCount] at h1 h2
      exact ⟨(Value.counts_adt_set hk).1 (by omega), fun _ =>
        ⟨(Value.counts_adt_set hk).2.2 (by omega), (Value.counts_adt_set hk).2.1 (by omega)⟩⟩
  | step hk _ _ _ _ hR hrK₁ _ hwR _ _ _ ih =>
      obtain ⟨hb, hnv⟩ := hR.botVml
      have h1 := hwR.rlFreeCount_add (.inr hR) hrK₁
      have h2 := hwR.openMbCount_add hrK₁ hb hnv
      obtain ⟨ih₁, ih₂⟩ := ih
      refine ⟨(Value.counts_adt_set hk).1 (by omega), fun hw => ?_⟩
      obtain ⟨ih₃, ih₄⟩ := ih₂ hw
      exact ⟨(Value.counts_adt_set hk).2.2 (by omega), (Value.counts_adt_set hk).2.1 (by omega)⟩

/-- **A walk write decreasing the anchor's lexicographic measure decreases the environment's**
    (the anchor is reached along a folded spine, off a `⊥` and off a VML; a folded value is no
    live reservation, so the write is additive for `Value.rlFreeCount`). -/
theorem Env.walkWrite_lex_lt {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {hd hd' : Option AdtHeader} {τs τs' : List BC.Ty}
    {vs vs' : List Value} {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false hd τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false hd' τs' vs' ηs' ζ' φ') out)
    (hlt : Prod.Lex (· < ·) (· < ·)
      ((Value.adt T n false hd' τs' vs' ηs' ζ' φ').openMbCount,
        (Value.adt T n false hd' τs' vs' ηs' ζ' φ').rlFreeCount)
      ((Value.adt T n false hd τs vs ηs ζ φ).openMbCount,
        (Value.adt T n false hd τs vs ηs ζ φ).rlFreeCount)) :
    Prod.Lex (· < ·) (· < ·) ((Ω.update i out).openMbCount, (Ω.update i out).rlFreeCount)
      (Ω.openMbCount, Ω.rlFreeCount) := by
  have h1 := hwK.openMbCount_add hrK (Value.FoldedSpineAlong.var_bot_not_mem hQ).2 hQ.noVml
  have h2 := hwK.rlFreeCount_add (.inl fun old hr => by
    obtain rfl := Read.det hr hrK
    rfl) hrK
  have h3 := Env.rlFreeCount_update (out := out) hget
  rcases Prod.lex_def.mp hlt with hlt | ⟨he, hlt⟩
  · exact .left _ _ (Env.openMbCount_update_lt hget (by omega))
  · rw [Env.openMbCount_update_eq hget (by simp only at he; omega)]
    exact .right _ (by simp only at hlt; omega)

/-! ### Round m7: the walk measure's third component and the progress residues -/

mutual
/-- Proof-only (round m7, w3; round m10: an activated reserved loan counts as any node): **the
    nodes a walk step can still rewrite**: a node not below a `⊥` or a VML counts one; those two
    count nothing. A ⊥ or VML leaf lowers it by its node's count; a de-reservation keeps it, an
    ARL wrap raises it (both lower `rlFreeCount` first). -/
def Value.walkNodes : Value → Nat
  | .bot _ _ | .virtualMutLoan .. => 0
  | .mutBorrow _ _ _ _ _ v | .ifThenElse _ _ v _ _ | .var _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .activatedResBorrow _ _ _ _ v
  | .activatedResLoan _ _ _ _ _ v
  | .cyclicResLoan _ _ _ _ _ _ _ v | .box v => v.walkNodes + 1
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ => Values.walkNodes vs + 1
  | .lit _ _ | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow .. | .resBorrow .. | .cyclicResBorrow .. | .fnPtr .. => 1

def Values.walkNodes : List Value → Nat
  | [] => 0
  | v :: vs => v.walkNodes + Values.walkNodes vs
end

/-- Proof-only (round m7): `Value.walkNodes` summed over the bindings. -/
def Env.walkNodes (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.walkNodes).sum

/-- Proof-only (round m7, w3): **the walk measure**, the lexicographic triple
    `(openMbCount, rlFreeCount, walkNodes)` (`reports/bc3-w3-m7.md` §1.3: the pair alone is kept
    by a VML realizing a RightForget site over a node with no open mutable borrow and no live
    reservation). -/
def Env.WalkLex (Ω' Ω : Env) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (Ω'.openMbCount, Ω'.rlFreeCount, Ω'.walkNodes)
    (Ω.openMbCount, Ω.rlFreeCount, Ω.walkNodes)

/-- A decrease of the pair is a decrease of the triple. -/
theorem Env.WalkLex.of_pair_m7w3 {Ω Ω' : Env}
    (h : Prod.Lex (· < ·) (· < ·) (Ω'.openMbCount, Ω'.rlFreeCount)
      (Ω.openMbCount, Ω.rlFreeCount)) : Env.WalkLex Ω' Ω := by
  rcases Prod.lex_def.mp h with h | ⟨he, h⟩
  · exact .left _ _ h
  · simp only at he h
    unfold Env.WalkLex
    rw [he]
    exact .right _ (.left _ _ h)

/-! ### Round m605B: the fourth component of the walk measure (FF-NORM) -/

/-- **An anchor fold of the walk is well formed and has valid type arguments** (round m10,
    from the walk's `Env.SimInvariantCore`): read along the folded spine of a binding. -/
theorem Env.SimInvariantCore.anchorFacts_m10w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) :
    (∀ τ ∈ τs, τ.ValidLifetimes (Env.hctx Γ Ω)) ∧
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hmem := List.mem_of_getElem? hb
  have hv := (hwf.allLive _ hmem).read hrK
  simp only [Value.AllValidLifetimes] at hv
  exact ⟨hv.2.1, Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ⟩

/-- **The de-reservation's re-check premise at a walk anchor's field** (round m14, w3):
    `deres_recheckH_m14w3` with the latest future's well-formedness from the reservation's. -/
theorem Env.SimInvariantCore.deresRecheckH_m14w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) :
    ∀ Α Y, BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) Α
        (.mutLoan β (latestFuture τ_f τs_l)) Y →
      BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) Α
        (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC Y := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  unfold Value.WellFormed at hnwf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hwf', hws⟩ := hnwf
  have hwL : BC.Ty.WellFormed D Δ.toBC (latestFuture τ_f τs_l) := by
    rcases List.mem_cons.mp (latestFuture_mem τ_f τs_l) with he | hm
    · rw [he]
      exact hwf'
    · exact hws _ hm
  exact deres_recheckH_m14w3 hwf.declsWf hwL

/-- (S) `Env.WalkSpineOk` is trivial at a current-frame binding (round m136D, port of
    `m135DD_spineOk_cur`). -/
theorem Env.WalkSpineOk.cur_m136D {Γ : BC.LftCtx} {Ω : Env} {i : Nat} (K : Value) (P : PathElems)
    (hi : i < Ω.curFrame.bindings.length) : Env.WalkSpineOk Γ Ω i K P :=
  fun hge => absurd hge (by omega)

/-- (U) `Env.CrossedUnburied` is trivial at a current-frame binding (round m136D). -/
theorem Env.CrossedUnburied.cur_m136D {Ω : Env} {i : Nat} (root : Value) (Pleaf : PathElems)
    (hi : i < Ω.curFrame.bindings.length) : Env.CrossedUnburied D Ω i root Pleaf :=
  fun _ _ _ _ _ _ _ _ _ _ hge => absurd hge (by omega)

/-- **The walk gate at a current-frame binding selects hidden initial lifetimes only** (round
    m136D, port of `m135DD_gate_cur`): the hidden-unprotected FKS subjects and the hidden
    `∅`-viewed borrows. -/
theorem Env.WalkGate.cur_m136D {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat}
    {root : Value} {Q : PathElems} {α₀ : Lifetime} {α : Option Lifetime}
    (hi : i < Ω.curFrame.bindings.length) (h : Env.WalkGate D Γ Tr Ω i root Q α₀ α) :
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨ (α = none ∧ α₀ ∈ Ω.hidden) := by
  have hoff : ∀ d, Ω.curFrame.bindings.length ≤ Call.Env.outOffset (d + 1) Ω := fun d => by
    simp only [Call.Env.outOffset]
    omega
  rcases h with ⟨hge, -⟩ | ⟨d, hd, -⟩ | h | ⟨hge, -⟩ | h
  · exact absurd hge (by omega)
  · exact absurd (le_trans (hoff d) hd) (by omega)
  · rcases h with h | ⟨ho, -⟩
    · exact .inl h
    · exact absurd ho (by simp only [Env.OutsideCurFrame]; omega)
  · exact absurd hge (by omega)
  · exact .inr h

/-- `Env.walk_of_progressLex` for a lexicographic triple. -/
theorem Env.walk_of_progressLex3_m7w3 {α : Type} {r : α → α → Prop} {I Done : α → Prop}
    (μ : α → Nat × Nat × Nat)
    (h : ∀ a, I a → Done a ∨ ∃ b, r a b ∧ I b ∧
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (μ b) (μ a)) :
    ∀ a, I a → ∃ b, Relation.ReflTransGen r a b ∧ Done b := by
  have hwf : WellFounded (fun x y : α =>
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (μ x) (μ y)) :=
    InvImage.wf μ (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf
  intro a
  induction a using hwf.induction with
  | _ a ih =>
      intro ha
      rcases h a ha with hd | ⟨b, hab, hb, hlt⟩
      · exact ⟨a, .refl, hd⟩
      · obtain ⟨c, hbc, hc⟩ := ih b hlt hb
        exact ⟨c, Relation.ReflTransGen.head hab hbc, hc⟩

/-- **The outermost prefix of a path carrying a property** (round m7, Route A′, for
    `Value.PendingSiteRA`; round m136D: any property, used for `Value.RealizableSiteRA_m135D`):
    among the prefixes of `Q` satisfying `S`, the shortest; none lies strictly above it. -/
theorem Env.outermostPrefix_m136D {S : PathElems → Prop} {Q : PathElems} (h : S Q) :
    ∃ Q', Q' <+: Q ∧ S Q' ∧ ∀ Q'' Z, Q' = Q'' ++ Z → Z ≠ [] → ¬ S Q'' := by
  classical
  have hex : ∃ j, S (Q.take j) := ⟨Q.length, by rw [List.take_length]; exact h⟩
  refine ⟨Q.take (Nat.find hex), List.take_prefix _ _, Nat.find_spec hex,
    fun Q'' Z he hZ hs => ?_⟩
  have hpre : Q'' <+: Q := (List.prefix_append Q'' Z).trans (he ▸ List.take_prefix _ _)
  have hlen : Q''.length < Nat.find hex := by
    have h1 := congrArg List.length he
    have h2 : (Q.take (Nat.find hex)).length ≤ Nat.find hex := List.length_take_le _ _
    have h3 : 0 < Z.length := List.length_pos_iff.mpr hZ
    simp only [List.length_append] at h1
    omega
  have hQ'' : Q.take Q''.length = Q'' := (List.prefix_iff_eq_take.mp hpre).symm
  exact Nat.find_min hex hlen (by rw [hQ'']; exact hs)

/-- Proof-only (round m136D, `reports/m135D-part-A.md` A5 Option 2): **a pending RightForget or
    activation site a walk leaf can realize**: in a NAMED binding (checked by the caller), the
    site's typing anchor is the field `k` of a folded value on the folded spine at `Qf`, the site
    path `Q₁` is a loan spine of the field (`Value.LoanSpineAlong false`, the paths a walk leaf
    writes), and a RightForget site's node `N` (named) is no `⊥` nor VML (`0 < N.walkNodes`). A
    `Value.PendingSiteRA` that is not realizable (anonymous binding, activated-content anchor,
    non-spine path, `⊥` / VML node) is not owed a realization: no walk leaf exists there, and a
    realized site stays a `Value.PendingSiteRA` (`reports/m135D-part-A.md` A2,
    `m135DA_pendingRA_persists`). -/
def Value.RealizableSiteRA_m135D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (Q : PathElems) : Prop :=
  ∃ (Qf Q₁ : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
    (φ : Bool) (hk : k < vs.length) (τ : BC.Ty),
    Q = Qf ++ .field k :: Q₁ ∧ root.TypeAnchor D (Qf ++ [.field k]) vs[k] τ ∧
    root.FoldedSpineAlong Qf ∧ Read root Qf (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    vs[k].LoanSpineAlong false Q₁ ∧
    ((∃ (N : Value) (ρ : Lifetime) (σ τQ : BC.Ty) (ΑQ : BC.LftSet),
        Value.StructAtD D true vs[k] τ Q₁ τQ ∧ Read vs[k] Q₁ N ∧ 0 < N.walkNodes ∧
        BC.LftLive Γh ρ ∧ BC.Subtype D Δ.toBC (Γh.killOpt (some ρ)) ΑQ N.toBC σ ∧
        BC.Forgettable D Δ.toBC Γh ΑQ true N.toBC ∧
        BC.SubtypeTF D Δ.toBC Γh ΑQ (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) τQ) ∨
      Value.SiteAct D Δ Γh vs[k] τ Q₁)

/-- Proof-only (round m141A, W3b of `reports/bc3-wD-m140.md`; port of m140D §5):
    **the uniform trigger subject of the walk** at `⟨i, W⟩`:
    * (T1) a failing TC-L subject (IFNH; hidden unprotected, or outer and not frozen);
    * (TR) a failing (R) subject at an IFR position of the current frame (hidden unprotected);
    * (T3) a live-viewed borrow below an outer landing slot, IFNH. -/
def Env.WalkTrigSubj_m140D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω₀ Ω : Env) (i : Nat)
    (W : PathElems) : Prop :=
  (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω ⟨i, W⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath ⟨i, W⟩ ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame ⟨i, W⟩ ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    ¬ Ω.InsideFoldedHidingChain ⟨i, W⟩ α₀ ∧ Ω.InsideFoldedNotHiding ⟨i, W⟩ α₀ ∧
    ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∨
  (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω ⟨i, W⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain ⟨i, W⟩ α₀ ∧
    i < Ω.curFrame.bindings.length ∧ Ω.InsideFoldedRevealable_m140D ⟨i, W⟩ α₀ ∧
    ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∨
  (∃ (P S : PathElems) (α₁ : Lifetime) (ℓ : LoanId) (a₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (β : Lifetime), W = P ++ S ∧ Env.LandingSlot Ω₀ Ω i P α₁ ∧
    EnvRead Ω ⟨i, W⟩ (.mutBorrow ℓ a₀ (some a) τ_p_0 τ_p w) ∧
    Ω.InsideFoldedNotHiding ⟨i, W⟩ β)

/-- **The walk is not done iff a trigger subject exists** (round m141A, port of m140D). -/
theorem Env.walkTrig_iff_m140D {Γ : BC.LftCtx} {Ω₀ Ω : Env} :
    (¬ Env.WrapDoneRW_m140D D Δ Γ Ω ∨ Env.LandingTriggerI_m140D Ω₀ Ω) ↔
      ∃ i W, Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W := by
  constructor
  · rintro (h | ⟨i, P, α₀, S, ℓ, a₀, a, τ_p_0, τ_p, w, β, hslot, hr, hin⟩)
    · by_cases hL : Env.WrapDoneL D Δ Γ Ω
      · have hR : ¬ Env.FksV2RW_m140D D Δ Γ Ω := fun hR => h ⟨hL, hR⟩
        unfold Env.FksV2RW_m140D at hR
        push Not at hR
        obtain ⟨⟨i, W⟩, ℓ, α₀, α, τ_p_0, τ_p, w, hr, hα, hch, hcur, hin, hnt⟩ := hR
        exact ⟨i, W, .inr (.inl ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hα, hch, hcur, hin, hnt⟩)⟩
      · unfold Env.WrapDoneL at hL
        push Not at hL
        obtain ⟨⟨i, W⟩, ℓ, α₀, α, τ_p_0, τ_p, w, ⟨hr, hv, hc, hch⟩, hin, hnt⟩ := hL
        exact ⟨i, W, .inl ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hv, hc, hch, hin, hnt⟩⟩
    · exact ⟨i, P ++ S, .inr (.inr ⟨P, S, α₀, ℓ, a₀, a, τ_p_0, τ_p, w, β, rfl, hslot, hr, hin⟩)⟩
  · rintro ⟨i, W, ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hv, hc, hch, hin, hnt⟩ |
      ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hα, hch, hcur, hin, hnt⟩ |
      ⟨P, S, α₁, ℓ, a₀, a, τ_p_0, τ_p, w, β, rfl, hslot, hr, hin⟩⟩
    · exact .inl fun hd => hnt (hd.1 ⟨i, W⟩ ℓ α₀ α τ_p_0 τ_p w ⟨hr, hv, hc, hch⟩ hin)
    · exact .inl fun hd => hnt (hd.2 ⟨i, W⟩ ℓ α₀ α τ_p_0 τ_p w hr hα hch hcur hin)
    · exact .inr ⟨i, P, α₁, S, ℓ, a₀, a, τ_p_0, τ_p, w, β, hslot, hr, hin⟩

/-- **A trigger subject is at a position a walk leaf can write**: a named binding, the field `k`
    of a fold on a folded spine `Q`, a loan-spine path `S` of the field; and a mutable borrow is
    read there. (For TR, `Q` may pass activated reserved borrows; the binding is then in the
    current frame.) -/
theorem Env.WalkTrigSubj_m140D.normal {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat} {W : PathElems}
    (h : Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W) :
    ∃ (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
      (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
      (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (S : PathElems),
      W = Q ++ .field k :: S ∧ Ω.bindings[i]? = some (.named x, root) ∧
      root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false hd τs vs ηs ζ φ) ∧
      vs[k].LoanSpineAlong false S ∧
      ((Ω.curFrame.bindings.length ≤ i → ¬ root.InArlArbContent Q) ∧
        ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
          Read vs[k] S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) := by
  have key : ∀ {α₀ : Lifetime} {M : Value}, Ω.InsideFoldedRevealable_m140D ⟨i, W⟩ α₀ →
      EnvRead Ω ⟨i, W⟩ M →
      ∃ (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
        (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (S : PathElems),
        W = Q ++ .field k :: S ∧ Ω.bindings[i]? = some (.named x, root) ∧
        root.FoldedSpineAlong Q ∧ root.RevealableAlong Q ∧
        Read root Q (.adt T n false hd τs vs ηs ζ φ) ∧
        vs[k].LoanSpineAlong false S ∧ Read vs[k] S M := by
    intro α₀ M hin hr
    obtain ⟨x, root, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S, hπ, hb, hQ, hQr, hrK, -, hS, -⟩ :=
      hin.normal
    have hπ' : W = Q ++ .field k :: S := hπ
    have hrM : Read root (Q ++ .field k :: S) M := by
      cases hr with
      | base hl hr' =>
          have hl' : Ω.lookup i = some root := by simp [Env.lookup, hb]
          change Ω.lookup i = _ at hl
          rw [hl'] at hl
          cases hl
          rw [hπ'] at hr'
          exact hr'
    obtain ⟨v₁, h1, h2⟩ := hrM.split
    obtain rfl := Read.det h1 hrK
    obtain ⟨c, hc, hcM⟩ := Read.cons_iff.mp h2
    simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
    subst hc
    exact ⟨x, root, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S, hπ', hb, hQ, hQr, hrK, hS, hcM⟩
  have noArb : ∀ {β : Lifetime} {root : Value} {b : BC.Binder} {Q : PathElems},
      Ω.InsideFoldedNotHiding ⟨i, W⟩ β → Ω.bindings[i]? = some (b, root) →
      ∀ {k : Nat} {S : PathElems}, W = Q ++ .field k :: S → ¬ root.InArlArbContent Q := by
    intro β root b Q hin hb k S hW ⟨Q₀, R, u, hQ, hru, hu⟩
    obtain ⟨π_f, k', S', T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hP, ⟨x, v, hv, hvQ⟩, hrf, -, hυ,
      hvυ⟩ := hin
    have hpos' : π_f.pos = i := hpos
    rw [hpos', hb] at hv
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
    have hrf' : Read root π_f.projs (.adt T n false αs τs υs ηs ζ φ) := by
      cases hrf with
      | base hl hrd =>
          rw [Env.lookup, hpos', hb] at hl
          obtain rfl := Option.some.inj hl
          exact hrd
    have hall : root.VisibleAlongUpToFolded W := by
      have hP' : W = π_f.projs ++ .field k' :: S' := hP
      rw [hP', hrf'.visibleAlongUpToFolded_append]
      exact ⟨hvQ, Value.visibleAlongUpToFolded_cons.mpr
        ⟨υ, by simpa [Value.upToFoldedChildAt] using hυ, hvυ.upToFolded⟩⟩
    rw [hW, hQ, List.append_assoc, List.cons_append] at hall
    obtain ⟨c, hc, -⟩ := Value.visibleAlongUpToFolded_cons.mp
      ((hru.visibleAlongUpToFolded_append _).mp hall).2
    rcases hu with ⟨α, τ_p, β', τ_f, c', rfl⟩ | ⟨α, τ_p, τ_c, β', τ_f, c', rfl⟩
    · simp [Value.upToFoldedChildAt] at hc
    · simp [Value.upToFoldedChildAt] at hc
  rcases h with ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, -, -, -, hin, -⟩ |
    ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, -, -, hcur, hin, -⟩ |
    ⟨P, S, α₁, ℓ, a₀, a, τ_p_0, τ_p, w, β, -, -, hr, hin⟩
  · obtain ⟨x, root, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S, hπ, hb, hQ, -, hrK, hS, hM⟩ :=
      key hin.toIFR_m140D hr
    exact ⟨x, root, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S, hπ, hb, hQ, hrK, hS,
      fun _ => noArb hin hb hπ, ℓ, α₀, α, τ_p_0, τ_p, w, hM⟩
  · obtain ⟨x, root, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S, hπ, hb, hQ, -, hrK, hS, hM⟩ :=
      key hin hr
    exact ⟨x, root, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S, hπ, hb, hQ, hrK, hS,
      fun hge => absurd hcur (by omega), ℓ, α₀, α, τ_p_0, τ_p, w, hM⟩
  · obtain ⟨x, root, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S', hπ, hb, hQ, -, hrK, hS, hM⟩ :=
      key hin.toIFR_m140D hr
    exact ⟨x, root, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S', hπ, hb, hQ, hrK, hS,
      fun _ => noArb hin hb hπ, ℓ, a₀, some a, τ_p_0, τ_p, w, hM⟩

/-- **No T3 trigger at a current-frame binding** (round m386B; port of m381I's
    `trig_cur_notT3_m381I`, `reports/bc3-wI-m381.md` cp. 3): a landing slot lies outside the End
    entry's current frame, which has the walk state's length (`hlen`, B8's
    `Env.curLen_walkState_m386B`). A current-frame trigger is T1 (hidden unprotected only: the
    "outer, not frozen" disjunct needs `Env.OutsideCurFrame`) or TR. -/
theorem Env.WalkTrigSubj_m140D.curNotT3_m386B {Γ : BC.LftCtx} {Ω₀ Ω₁ : Env} {i : Nat}
    {W : PathElems} (ht : Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω₁ i W)
    (hcur : i < Ω₁.curFrame.bindings.length)
    (hlen : Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length) :
    (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ ⟨i, W⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω₁.VisiblePath ⟨i, W⟩ ∧
      α₀ ∈ Ω₁.hidden.toFinset \ Env.prot Γ Ω₁ ∧
      ¬ Ω₁.InsideFoldedHidingChain ⟨i, W⟩ α₀ ∧ Ω₁.InsideFoldedNotHiding ⟨i, W⟩ α₀ ∧
      ¬ HasType D Δ (Env.hctx Γ Ω₁) ∅ w τ_p) ∨
    (∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ ⟨i, W⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      α₀ ∈ Ω₁.hidden.toFinset \ Env.prot Γ Ω₁ ∧ ¬ Ω₁.InsideFoldedHidingChain ⟨i, W⟩ α₀ ∧
      Ω₁.InsideFoldedRevealable_m140D ⟨i, W⟩ α₀ ∧
      ¬ HasType D Δ (Env.hctx Γ Ω₁) ∅ w τ_p) := by
  rcases ht with ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hv, hc, hch, hin, hnt⟩ |
      ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hα, hch, -, hin, hnt⟩ |
      ⟨P, S, α₁, ℓ, a₀, a, τ_p_0, τ_p, w, β, -, hslot, -, -⟩
  · rcases hc with hc | ⟨ho, -⟩
    · exact .inl ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hv, hc, hch, hin, hnt⟩
    · exact absurd ho (by simp only [Env.OutsideCurFrame]; omega)
  · exact .inr ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hα, hch, hin, hnt⟩
  · exact absurd hslot.1 (by omega)

/-- **The reduced current-frame trigger subject** (round m386B; port of m381I's
    `trig_cur_view_m381I`, `reports/bc3-wI-m381.md` cp. 3): with the walk state's
    `Env.FrozenKillStepsPreWrap` (carried by `Env.postWalk_carry`), a current-frame trigger is
    `MB(α₀, some a, τ_p, w)` at an IFR position, `α₀` hidden unprotected, not in a fold hiding its
    chain, `w` typed at `τ_p` in `kill(α₀)` but not in `Γ^Ω` (an `∅` view is excluded: the pre-wrap
    FKS types it in `Γ^Ω`). The premises of row `Env.ProgressOpen.candidateT_m206C`. -/
theorem Env.WalkTrigSubj_m140D.curView_m386B {Γ : BC.LftCtx} {Ω₀ Ω₁ : Env} {i : Nat}
    {W : PathElems} (ht : Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω₁ i W)
    (hcur : i < Ω₁.curFrame.bindings.length)
    (hlen : Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω₁) :
    ∃ (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ ⟨i, W⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
      α₀ ∈ Ω₁.hidden.toFinset \ Env.prot Γ Ω₁ ∧ ¬ Ω₁.InsideFoldedHidingChain ⟨i, W⟩ α₀ ∧
      Ω₁.InsideFoldedRevealable_m140D ⟨i, W⟩ α₀ ∧
      HasType D Δ ((Env.hctx Γ Ω₁).killOpt (some α₀)) ∅ w τ_p ∧
      ¬ HasType D Δ (Env.hctx Γ Ω₁) ∅ w τ_p := by
  have key : ∀ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ ⟨i, W⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω₁.VisiblePath ⟨i, W⟩ →
      α₀ ∈ Ω₁.hidden.toFinset \ Env.prot Γ Ω₁ → ¬ Ω₁.InsideFoldedHidingChain ⟨i, W⟩ α₀ →
      Ω₁.InsideFoldedRevealable_m140D ⟨i, W⟩ α₀ → ¬ HasType D Δ (Env.hctx Γ Ω₁) ∅ w τ_p →
      ∃ (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        EnvRead Ω₁ ⟨i, W⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
        α₀ ∈ Ω₁.hidden.toFinset \ Env.prot Γ Ω₁ ∧ ¬ Ω₁.InsideFoldedHidingChain ⟨i, W⟩ α₀ ∧
        Ω₁.InsideFoldedRevealable_m140D ⟨i, W⟩ α₀ ∧
        HasType D Δ ((Env.hctx Γ Ω₁).killOpt (some α₀)) ∅ w τ_p ∧
        ¬ HasType D Δ (Env.hctx Γ Ω₁) ∅ w τ_p := by
    intro ℓ α₀ α τ_p_0 τ_p w hr hv hα hch hin hnt
    obtain ⟨hn, hs⟩ := hfks ⟨i, W⟩ ℓ α₀ α τ_p_0 τ_p w ⟨hr, hv, .inl hα, hch⟩
    cases α with
    | none => exact absurd (hn rfl) hnt
    | some a => exact ⟨ℓ, α₀, a, τ_p_0, τ_p, w, hr, hα, hch, hin, hs (by simp), hnt⟩
  rcases ht.curNotT3_m386B hcur hlen with
    ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hv, hα, hch, hin, hnt⟩ |
    ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, hα, hch, hin, hnt⟩
  · exact key ℓ α₀ α τ_p_0 τ_p w hr hv hα hch hin.toIFR_m140D hnt
  · exact key ℓ α₀ α τ_p_0 τ_p w hr hin.revealable.2 hα hch hin hnt

/-- Proof-only (round m141A, port of m140D §6): **the site is on a trigger**: `Qs` is the OUTERMOST realizable site at a prefix of the path of
    a trigger subject of the binding `i`. Every row of the RA dispatch takes it in place of
    `hsite` / `hout`. -/
def Env.SiteOnTrigger_m140D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω₀ Ω : Env) (i : Nat)
    (root : Value) (Qs : PathElems) : Prop :=
  ∃ Z, Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i (Qs ++ Z) ∧
    Value.RealizableSiteRA_m135D D Δ (Env.hctx Γ Ω) root Qs ∧
    ∀ Q'' Z', Qs = Q'' ++ Z' → Z' ≠ [] →
      ¬ Value.RealizableSiteRA_m135D D Δ (Env.hctx Γ Ω) root Q''

/-- From a trigger subject with a realizable site at a prefix of its path: the outermost one
    (round m471B: at a prefix of the trigger's path). -/
theorem Env.SiteOnTrigger_m140D.of_prefix {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat} {root : Value}
    {W Q' Z : PathElems} (ht : Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W) (hW : W = Q' ++ Z)
    (hs : Value.RealizableSiteRA_m135D D Δ (Env.hctx Γ Ω) root Q') :
    ∃ Qs, Env.SiteOnTrigger_m140D D Δ Γ Ω₀ Ω i root Qs ∧ ∃ Y, W = Qs ++ Y := by
  obtain ⟨Qs, ⟨Z₀, hQ'⟩, hsite, hout⟩ := Env.outermostPrefix_m136D
    (S := fun Q => Value.RealizableSiteRA_m135D D Δ (Env.hctx Γ Ω) root Q) hs
  refine ⟨Qs, ⟨Z₀ ++ Z, ?_, hsite, hout⟩, Z₀ ++ Z, by rw [← List.append_assoc, hQ', ← hW]⟩
  rw [← List.append_assoc, hQ', ← hW]
  exact ht

/-! ### Round m208A: clause (U) at a realized site that is not buried (repair of m206C) -/

/-- Deep below `⊥` is closed under extension of the path (round m208A; m206C's
    `Value.BelowBotD.append_m206C`). -/
theorem Value.BelowBotD.append_m208A {root : Value} {S : PathElems} (h : root.BelowBotD D S)
    (T : PathElems) : root.BelowBotD D (S ++ T) := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  exact ⟨Q, v, τ, S₁, S₂ ++ T, A, by simp [List.append_assoc], hanc, hst⟩

/-- Activated content is closed under extension of the path (round m208A; m206C's
    `Value.InArlArbContent.append_m206C`). -/
theorem Value.InArlArbContent.append_m208A {root : Value} {P : PathElems}
    (h : root.InArlArbContent P) (T : PathElems) : root.InArlArbContent (P ++ T) := by
  obtain ⟨Q₀, R, u, rfl, hr, hu⟩ := h
  exact ⟨Q₀, R ++ T, u, by simp [List.append_assoc], hr, hu⟩

/-- **A loan spine without activations enters no activated content** (round m208A). -/
theorem Value.LoanSpineAlong.not_inArlArb_m208A {v : Value} {S : PathElems}
    (h : v.LoanSpineAlong false S) : ¬ v.InArlArbContent S := by
  rintro ⟨S₀, R, u, rfl, hru, hu⟩
  have hx := Value.LoanSpineAlong.read_suffix S₀ h hru
  rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · simp [Value.LoanSpineAlong] at hx
  · simp [Value.LoanSpineAlong] at hx

/-- **The path of a trigger subject of an outer binding enters no activated content** (round
    m208A): above the trigger's fold by `Env.WalkTrigSubj_m140D.normal` (an IFNH subject), below
    it by the field's loan spine, which crosses no activated node. -/
theorem Env.WalkTrigSubj_m140D.notArb_m208A {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat}
    {W : PathElems} {x : String} {root : Value} (h : Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hi : Ω.curFrame.bindings.length ≤ i) :
    ¬ root.InArlArbContent W := by
  obtain ⟨x', root', Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S, rfl, hb', -, hrK, hS, hnA, -⟩ :=
    h.normal
  rw [hb] at hb'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rintro ⟨Q₀, R, u, hW, hru, hu⟩
  rcases List.append_eq_append_iff.mp hW with ⟨a', hQ₀, hR⟩ | ⟨c', hQ, hR⟩
  · cases a' with
    | nil => simp at hR
    | cons e a'' =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hR
        subst hQ₀
        obtain ⟨v₁, h₁, h₂⟩ := hru.split
        obtain rfl := Read.det h₁ hrK
        obtain ⟨c, hc, hcu⟩ := Read.cons_iff.mp h₂
        simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
        subst hc
        exact Value.LoanSpineAlong.not_inArlArb_m208A hS ⟨a'', R, u, rfl, hcu, hu⟩
  · cases c' with
    | nil => simp at hR
    | cons e c'' =>
        obtain ⟨rfl, -⟩ := List.cons.inj hR
        exact hnA hi ⟨Q₀, c'', u, hQ, hru, hu⟩

/-- Proof-only (round m364A; correction C1 of `reports/bc3-wC-m355.md` cp. 3 / 5, over the
    tightened slots of round m359B, C2 of `reports/bc3-wC-m358.md`): **the End-run burial of the
    outer landing slots** — every mutable borrow at or strictly below an outer landing slot
    (`Env.LandingSlot`) of the End is, at the walk's state, off the binding's folded spine or in
    activated content. m353I's stronger `Env.OuterSlotOffSpine_m353I` (the slot itself off spine)
    is FALSE at m355C's crate KRB (a reserved-borrow head activated as an `ARB` on an outer spine);
    C1 holds there (everything below the head is the `ARB`'s content). With `outer_mb_syn` at the
    walk's state it refutes every walk trigger at an outer binding
    (`Env.WalkTrigSubj_m140D.outer_false_m358C`); both facts at B8's walk states are the row
    `Env.WalkOpen.outerInert_m364A` (round B4 of design D3). Round m366A: the row is narrowed to
    this fact (`Env.WalkOpen.slotBuried_m366A`; FALSE at degenerate coordinates of
    `Env.LandingSlot`, `Tests/M366ADegenScratch.lean`). Round m374A: over C3's slots it is PROVED
    at every reached walk state (`Env.OuterSlotSubjBuried_m355C.walkState_m374A`) and the row is
    deleted. -/
def Env.OuterSlotSubjBuried_m355C (Ω₀ Ω : Env) : Prop :=
  ∀ (i : Nat) (P S : PathElems) (α₁ : Lifetime) (x : String) (root : Value) (ℓ : LoanId)
    (a₀ : Lifetime) (a : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Env.LandingSlot Ω₀ Ω i P α₁ → Ω.bindings[i]? = some (.named x, root) →
    Read root (P ++ S) (.mutBorrow ℓ a₀ a τ_p_0 τ_p w) →
    ¬ root.FoldedSpineAlong (P ++ S) ∨ root.InArlArbContent (P ++ S)

/-- A read of the environment at a binding read off its value (round m364A). -/
theorem EnvRead.read_of_get_m364A {Ω : Env} {i : Nat} {b : BC.Binder} {root v : Value}
    {W : PathElems} (h : EnvRead Ω ⟨i, W⟩ v) (hb : Ω.bindings[i]? = some (b, root)) :
    Read root W v := by
  obtain ⟨b', root', hb', hr⟩ := EnvRead.iff_bindings.mp h
  rw [hb] at hb'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  exact hr

/-- **The path of a walk trigger subject is a folded spine** (round m364A; m353I's argument):
    above the trigger's fold by `Env.WalkTrigSubj_m140D.normal`, below it by the field's loan
    spine (`Value.LoanSpineAlong.foldedSpine`). -/
theorem Env.WalkTrigSubj_m140D.foldedSpine_m364A {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat}
    {W : PathElems} {x : String} {root : Value} (h : Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W)
    (hb : Ω.bindings[i]? = some (.named x, root)) : root.FoldedSpineAlong W := by
  obtain ⟨x', root', Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S, hW, hb', hQ, hrK, hS, -, -⟩ :=
    h.normal
  rw [hb] at hb'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  rw [hW, Value.FoldedSpineAlong.append_iff_tuD hrK]
  refine ⟨hQ, ?_⟩
  rw [Value.foldedSpineAlong_cons_iff]
  exact ⟨⟨vs[k], by simp [List.getElem?_eq_getElem hk], trivial⟩, vs[k],
    by simp [Value.childAt, List.getElem?_eq_getElem hk], Value.LoanSpineAlong.foldedSpine S hS⟩

/-- **No walk trigger at an outer binding** (round m364A; m358C's
    `Env.WalkTrigSubj_m140D.outer_false_m358C`, `Tests/M358CWayIScratch.lean`, correction (a) of
    `reports/bc3-wC-m358.md`): under `outer_mb_syn` (`Env.OuterMbSyn_m353I`) and the slot burial C1
    (`Env.OuterSlotSubjBuried_m355C`) at the walk's state, a trigger subject (no realizable site
    needed) at a binding outside the current frame is impossible: a T1 subject is a mutable borrow
    on a folded spine (`foldedSpine_m364A`), outside activated content (`notArb_m208A`) and outside
    every fold hiding its chain, whose initial lifetime is neither frozen nor frozen-reached (hidden
    unprotected, or outside `frozen ∪ hidden`); a T3 subject is a mutable borrow below a landing
    slot, on a folded spine, outside activated content; a T2 subject is current-frame. Read by the
    dispatch `Env.postWalk_progress_m7w3` before both reads of row `candidateT_m206C`. -/
theorem Env.WalkTrigSubj_m140D.outer_false_m358C {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat}
    {W : PathElems} (h : Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W)
    (hi : Ω.curFrame.bindings.length ≤ i) (hhw : Env.HiddenWf Γ Ω)
    (hB : Env.OuterMbSyn_m353I Γ Ω) (hS : Env.OuterSlotSubjBuried_m355C Ω₀ Ω) : False := by
  obtain ⟨x, root, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := h.normal
  have hsp : root.FoldedSpineAlong W := h.foldedSpine_m364A hb
  have hna : ¬ root.InArlArbContent W := h.notArb_m208A hb hi
  rcases h with ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, -, hc, hch, -, -⟩ |
      ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, -, -, hcur, -, -⟩ |
      ⟨P, S', α₁, ℓ, a₀, a, τ_p_0, τ_p, w, β, hW', hslot, hr, -⟩
  · have hfz : α₀ ∉ Γ.frozen := by
      rcases hc with hc | ⟨-, hc⟩
      · exact hhw.hidden_not_frozen_m147D α₀ (List.mem_toFinset.mp (Finset.mem_sdiff.mp hc).1)
      · exact fun hf => hc (Finset.mem_union_left _ hf)
    have hfrz : α₀ ∉ Env.frz Γ Ω := by
      rcases hc with hc | ⟨-, hc⟩
      · exact fun hf => (Finset.mem_sdiff.mp hc).2 (Env.frz_subset_prot Γ Ω hf)
      · exact fun hf => hc (Finset.mem_union_right _ (Env.frz_subset_hidden Γ Ω hf))
    rcases hB i x root W ℓ α₀ α τ_p_0 τ_p w hi hb (hr.read_of_get_m364A hb) hfz hfrz with
      h₁ | h₁
    · exact h₁ hsp
    · exact hch (Value.InsideFoldedHidingChainAlong.toEnv hb h₁)
  · exact absurd hi (Nat.not_le.mpr hcur)
  · subst hW'
    rcases hS i P S' α₁ x root ℓ a₀ (some a) τ_p_0 τ_p w hslot hb (hr.read_of_get_m364A hb) with
      h₁ | h₁
    · exact h₁ hsp
    · exact hna h₁

/-- **(U) at a realized site that is not buried** (round m208A, repair of
    `reports/bc3-wC-m206.md` cp. 5; m206C's `Env.CrossedUnburied.of_leaf_m206C` with both
    halves discharged): if the outermost realizable site `Qs` on a trigger's path is not deep
    below a `⊥` of an outer binding (`hnb`, the dispatch's branch condition), no borrow the
    realizing leaf crosses is deep below a `⊥` (`Value.BelowBotD.append_m208A`) or in activated
    content (`Env.WalkTrigSubj_m140D.notArb_m208A`). -/
theorem Env.CrossedUnburied.of_siteOnTrigger_m208A {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat}
    {x : String} {root : Value} {Qs : PathElems}
    (hst : Env.SiteOnTrigger_m140D D Δ Γ Ω₀ Ω i root Qs)
    (hb : Ω.bindings[i]? = some (.named x, root))
    (hnb : ¬ (Ω.curFrame.bindings.length ≤ i ∧ root.BelowBotD D Qs)) :
    Env.CrossedUnburied D Ω i root Qs := by
  intro P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP _ hi
  obtain ⟨Z, ht, -, -⟩ := hst
  refine ⟨fun h => hnb ⟨hi, hP ▸ h.append_m208A _⟩, fun h => ht.notArb_m208A hb hi ?_⟩
  rw [hP]
  simpa [List.append_assoc] using h.append_m208A (.deref :: P₂ ++ Z)

/-- Proof-only (round m7): **the premises of the walk's progress** at a reached state `Ω₁` (those
    of `Env.postWalk_progress_m7w3` but the trigger). The `Env.SimInvariant` at `Ω₀` is the
    invariant after rounds m90I / m98I (landing stored only for the outer frames) and m114D
    (`fks_view_hid`); the outer landing clause is also passed separately (round m98I). Round
    m132D (`reports/bc3-wI-m130.md` plan R1): the conjunct `Env.P3DNext` (P3D at the walk state,
    read by no proved lemma, only a hypothesis of the rows of `Env.ProgressOpen`) is dropped, with
    the B8 thread that produced it (`Env.P3DK` at the walk's start). Round m447A
    (`reports/bc3-wA-m447.md`): one more LAST conjunct, stage (E)'s phase-start facts
    (`ReorgEnd.PinIfHard_m447A`: DF′ and the pinning invariant at `Ω₀` when a named current-frame
    root is not endable), supplied by B8's hypothesis of the same name; with the run above they give
    the pinning invariant at the End run's exit (`ReorgEnd.PinIfHard_m447A.run`), read by the row
    `candidateT_m206C` (`Env.ProgressPremises.pinExit_m447A`). -/
def Env.ProgressPremises (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Φ : Nat → Finset Lifetime) (Alpha : Finset Lifetime) (Ω₀ Ω : Env) (Γh : BC.LftCtx)
    (Ω₁ : Env) : Prop :=
  Env.SimInvariant D Δ Γ [] Ω₀ ∧
  (∃ (Ω_b Ω_f : Env) (Ω'_r : BC.Env), ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b ∧
    ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f ∧
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f ∧ Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω) ∧
  Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true ∧
  Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω ∧ Ω.ClosedCycles ∧
  Ω.BorrowDepAcyclic ∧ Env.HiddenWf (Γ.endLifetimes Alpha) Ω ∧
  Env.OuterFrozen (Γ.endLifetimes Alpha) Ω ∧ Env.OuterPinned (Γ.endLifetimes Alpha) Ω ∧
  Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω ∧
  Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden ∧
  Env.AnchorsContained (Γ.endLifetimes Alpha) Ω ∧ Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω ∧
  Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
    (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ ∧
  BC.NoOutliveFrozen Γ Alpha ∧ Env.LoansLandedOuter D Γ Ω₀ ∧
  Γh = Env.hctx (Γ.endLifetimes Alpha) Ω₁ ∧ Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
  ReorgEnd.PinIfHard_m447A D Δ Γ Alpha Ω₀

/-- (round m447A) **Stage (E) from a walk state's premises**: when a named current-frame root of
    the End's entry `Ω₀` is not endable (the CallPtr `End {γ}`), the End run's exit `Ω_f` (from which
    the metadata End leads to the walk's start) satisfies the pinning invariant
    (`Env.PinInv_m447A`): every mutable borrow of a relevant root whose initial lifetime is hidden
    and unprotected in `kill(Γ, Α)` at `Ω₀`, at a pinnable position, has a forgettable
    ancestor-or-self in the phase context or lies below the destination's entry cover. -/
theorem Env.ProgressPremises.pinExit_m447A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hne : ReorgEnd.NonEndableCurRoot_m376A D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀) :
    ∃ (Ω_b Ω_f : Env), ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b ∧
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f ∧
      Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω ∧
      ∃ g : Lifetime → Prop, (∀ a, a ∈ Ω₀.hidden → a ∉ Env.prot (Γ.kill Alpha) Ω₀ → g a) ∧
        Env.PinInv_m447A D Δ (Env.hctx (Γ.kill Alpha) Ω₀) (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω₀)
          (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω₀) g
          (fun α₀ η => η = α₀ ∨ η ∈ Ω₀.chain α₀) Ω_f := by
  obtain ⟨hinv, ⟨Ω_b, Ω_f, _, hbatch, hsteps, -, hend⟩, -, -, -, -, -, -, -, -, -, -, -, -, hgroup,
    -, -, -, hPin⟩ := hpp
  exact ⟨Ω_b, Ω_f, hbatch, hsteps, hend, hPin.run hinv hgroup hne hbatch hsteps⟩

/- Round m374A (rounds C3 and C1, `reports/bc3-wA-m374.md`): the residue `Env.WalkOpen` (moved
   here from `Cleanup/PostWalk.lean` in round m364A) and its open proof `Env.WalkOpen.residue_TODO`
   are DELETED with their single row `slotBuried_m366A` (the slot burial C1 at the walk's states;
   m366A: FALSE at degenerate coordinates of the drop-robust `Env.LandingSlot`, at a reachable use —
   crate KRD, `reports/bc3-wI-m370.md` cp. 1). Under correction C3 (`Env.LandingSlot` with
   `Value.DropFaithful_m374A`, coordinates faithful to the closing drop) the slot burial is PROVED
   from the End's entry (`Env.OuterSlotSubjBuried_m355C.walkState_m374A`,
   `Call/Frame/SlotInvEnd374.lean`: the slot invariant carried along the End run with m360A's run
   fact, the metadata End, the closing drop and the walk) and passed to the dispatch
   `Env.postWalk_progress_m7w3` as the hypothesis `hsb` by B8 (through `Env.postPhaseWalk_kit` /
   `Env.postPhaseWalk_walk`). Earlier rows of `Env.WalkOpen` and their verdicts: see the history
   in `reports/bc3-wA-m364.md` / `reports/bc3-wA-m366.md`. -/

/-- Proof-only (round m22, w3): **the crossing fact of a leaf in the field `k` of a fold, at its
    bad crossings**: a mutable borrow crossed by the leaf path `P` of the old field `v` (new field
    `f'`) and selected by `Sel` keeps the typing of its content at its promise, in every context
    `G ≥ Θ`, unless the crossing is in the good case (`Value.DrCrossGood_m19w3` at the fold's
    re-check context `Θ.killOpt ζ`, with `G` above it, for every declaration of `T`), where the
    new field's re-check gives it (`Value.WalkCrossTracked.of_bad_m22w3`). -/
def Value.WalkCrossBad_m22w3 (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (Α : BC.LftSet)
    (Sel : Lifetime → Option Lifetime → Prop) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List BC.Ty) (ηs : List Lifetime) (ζ : Option Lifetime)
    (k : Nat) (v f' : Value) (P : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w w' : Value), P = P₁ ++ .deref :: P₂ → Read v P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → Sel α₀ α →
    ∀ G : BC.LftCtx, BC.Ctx.Le Θ G → HasType D Δ G ∅ w τ_p →
    ¬ (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ctx.Le (Θ.killOpt ζ) G ∧ Value.DrCrossGood_m19w3 D Δ (Θ.killOpt ζ) G Α f'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ α) →
    HasType D Δ G ∅ w' τ_p

/-- **The leaf's crossing fact from its bad crossings** (round m22, w3): the good crossings
    (`Value.DrCrossGood_m19w3`) are typed by the new fold's well-formedness (the field's re-check
    at `Θ.killOpt ζ`, `Value.WellFormed.foldedField`) and `Value.DrCrossGood_m19w3.hasType`. -/
theorem Value.WalkCrossTracked.of_bad_m22w3 (hD : D.WellFormed) {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {Α : BC.LftSet} {Sel : Lifetime → Option Lifetime → Prop} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {f' : Value} {P : PathElems}
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ Θ Α)
    (hbad : Value.WalkCrossBad_m22w3 D Δ Θ Α Sel T n αs τs ηs ζ k vs[k] f' P) :
    Value.WalkCrossTracked D Δ Θ Sel (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P) := by
  intro P₁f P₂ ℓ α₀ α τ_p_0 τ_p w₁ w₂ hPf hr₁ hr₂ hsel G hle hold
  cases P₁f with
  | nil => simp at hPf
  | cons e P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hPf
      obtain ⟨rfl, hPf⟩ := hPf
      obtain ⟨c₁, hc₁, hr₁'⟩ := Read.cons_iff.mp hr₁
      obtain ⟨c₂, hc₂, hr₂'⟩ := Read.cons_iff.mp hr₂
      have hk₂ : k < (vs.set k f').length := by simpa using hk
      simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc₁
      simp only [Value.childAt, List.getElem?_eq_getElem hk₂, List.getElem_set_self,
        Option.some.injEq] at hc₂
      subst hc₁ hc₂
      by_cases hgood : ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Ctx.Le (Θ.killOpt ζ) G ∧ Value.DrCrossGood_m19w3 D Δ (Θ.killOpt ζ) G Α
              f' (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ α
      · obtain ⟨hwff', hfield⟩ := hwfK'.foldedField hk₂
        simp only [List.getElem_set_self] at hwff' hfield
        have hwfK'' := hwfK'
        obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := hwfK''
        simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
        have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk₂
        obtain ⟨hle', hg⟩ := hgood T_d hT hk'
        exact hg.hasType hD hle' (hwff'.weak hD).toBCWF (hfield T_d hT hk').2 hr₂'
      · exact hbad P₁ P₂ ℓ α₀ α τ_p_0 τ_p w₁ w₂ hPf hr₁' hr₂' hsel G hle hold hgood

/-- Proof-only (round m40, w3): **the pending positions after the closing drop**: those reaching,
    through the erased hidden shared loans (`DropCorr`), a pending position of `Ω`. -/
def Env.DropPd_m40w3 (Ω : Env) (Pd : Path → Prop) (q : Path) : Prop :=
  ∃ (Q' : PathElems) (r : Value), Ω.lookup q.pos = some r ∧
    DropCorr r r.dropDeadHidden Q' q.projs ∧ Pd ⟨q.pos, Q'⟩

/-! ### ARL-LIFT: measure and existence from the descent state (round m141A, W4b–W4c; port of
m140D §3–§4) -/

/-- **An ARL-LIFT step lowers the walk measure**: the open mutable borrows are kept, the free live
    reservations drop by one (the wrapped holder's), whatever the number of materialized loans. -/
theorem Env.PostWalkStepAL_m140D.walkLex {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω') :
    Env.WalkLex Ω' Ω := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, L, α', β', τ_p', τ_c',
    X, f', -, hget, hQ, hrK, hwK, -, -, hP, hrN, hwP, -, -, -, -, -, -, hN, rfl, -⟩ := h
  obtain ⟨hb, hnv⟩ := hP.botVml
  have h1 := hwP.rlFreeCount_add (.inr hP) hrN
  have h2 := hwP.openMbCount_add hrN hb hnv
  have h3 := Value.holdBit_le N
  have h4 := Value.holdBit_of_holds hN
  obtain ⟨h5, h6⟩ := Value.shrWrap_counts_m140D L (.activatedResLoan α' τ_p' τ_c' β' X N)
  rw [h6] at h1
  rw [h5] at h2
  simp only [Value.rlFreeCount, Value.openMbCount] at h1 h2
  refine Env.WalkLex.of_pair_m7w3 (Env.walkWrite_lex_lt hget hQ hrK hwK ?_)
  rw [(Value.counts_adt_set hk).2.2 (by omega)]
  exact .right _ ((Value.counts_adt_set hk).2.1 (by omega))

/-- **The measure of an AWc step** (round m332A; m323I's `walkLex`; round m423B: AWc; round
    m458B, per leaf of `Value.ActLeaf_m452I` — the former `measure`, whose only reader this was, is
    folded in): a dead wrap or a VML over the node counts no open mutable borrow, so
    `openMbCount` drops (the node holds one: the open-borrow conjunct), the first component; a
    de-reservation (only in an activated reserved BORROW's content, `Value.ActLeafC_m458B`) keeps
    `openMbCount` and lowers `rlFreeCount` by one (m452I's `actDemote_walkLex_m452I`), the second
    component. -/
theorem Env.PostWalkStepAWc_m419I.walkLex {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') : Env.WalkLex Ω' Ω := by
  obtain ⟨⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, hQ, hrK, hwK, hs, hc, -, hP,
      hrM, ⟨hleaf, hArb⟩, hwP, -, -, -, -, -, ⟨R, ℓ, α₀, α, τ_p_0, τ_p, v, hR, hbR, hvR⟩, -,
      rfl⟩, -⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have key : d.openMbCount = 0 → Env.WalkLex (Ω.update i out) Ω := by
    intro hd1
    have hbot : PathElem.bot ∉ Q ++ .loan :: P := by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
      exact ⟨hQ.bot_not_mem, hPf.bot_not_mem⟩
    have hvQ : root.NoVmlAlong (Q ++ .loan :: P) :=
      (Value.FoldedSpineAlong.noVml hQ).append hrK
        (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by subst he; simp [Value.actStored] at hs) hc
          (Value.FoldedSpineAlong.noVml hPf))
    have h1 := hwAll.openMbCount_add hrAll hbot hvQ
    have h3 := hR.openMbCount_le hbR hvR
    simp only [Value.openMbCount] at h3
    exact .left _ _ (Env.openMbCount_update_lt hget (by omega))
  /- round m507A: DEMOTE and SLR-W lower `rlFreeCount` by one, `openMbCount` kept; round m531A:
     SLR-W's content may lower `openMbCount` too (then the first component drops) -/
  have hres : d.openMbCount ≤ n.openMbCount ∧ d.rlFreeCount < n.rlFreeCount →
      Env.WalkLex (Ω.update i out) Ω := by
    rintro ⟨hdm, hdr⟩
    rcases hArb with hdw | ⟨a, τ_p₁, β', τ_f₁, c₀, rfl⟩
    · exact key hdw.counts.1
    · simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.actSet] at hwK
      /- content level: the de-reservation along a loan spine -/
      have hm₁ := hwP.openMbCount_add hrM hPf.bot_not_mem (Value.FoldedSpineAlong.noVml hPf)
      have hr₁ := Write.rlFreeCount_add hwP (.inr hP) hrM
      /- root level: the activated reserved borrow keeps its holder bit `0` -/
      have hm₂ := hwK.openMbCount_add hrK hQ.bot_not_mem (Value.FoldedSpineAlong.noVml hQ)
      have hr₂ := Write.rlFreeCount_add hwK (.inl fun old ho => by cases Read.det ho hrK; rfl) hrK
      simp only [Value.openMbCount, Value.rlFreeCount] at hm₂ hr₂
      by_cases hlt : out.openMbCount < root.openMbCount
      · exact .left _ _ (Env.openMbCount_update_lt hget hlt)
      have hmEq : out.openMbCount = root.openMbCount := by omega
      have hrLt : out.rlFreeCount < root.rlFreeCount := by omega
      have h1 := Env.openMbCount_update_eq hget hmEq
      have h2 := Env.rlFreeCount_update (out := out) hget
      unfold Env.WalkLex
      rw [h1]
      exact .right _ (.left _ _ (by omega))
  rcases hleaf with hdw | ⟨ρ, τ_N, rfl⟩ | ⟨ℓ', α₀', α', τ_p', v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩ |
    ⟨L, ℓ', α₀', α', τ_p', v_c, v'_c, vis, β₀, β, τ_f, τs, rfl, rfl, hh⟩
  · exact key hdw.counts.1
  · exact key rfl
  · exact hres ⟨by simp only [Value.openMbCount, le_refl], by simp only [Value.rlFreeCount]; omega⟩
  · obtain ⟨h5, h6⟩ := Value.shrWrap_counts_m140D L
      (.resLoan false ℓ' α₀' none τ_p' v'_c true β₀ β τ_f τs)
    obtain ⟨hc₁, hc₂⟩ := hh.counts
    refine hres ⟨?_, ?_⟩
    · rw [h5]
      simp only [Value.openMbCount]
      exact hc₁
    · rw [h6]
      simp only [Value.rlFreeCount]
      omega

/-- **The measure of a raise chain** (round m391A's `openMbCount_lt`; round m543A: lexicographic, AWc's
    form): a dead wrap or a VML over the leaf node `C` counts no open mutable borrow, so `openMbCount`
    drops (`C` holds one); a DEMOTE (`arbLeafA`) keeps `openMbCount` and lowers `rlFreeCount` by one; a
    header or stored-type raise changes neither count. -/
theorem Value.RaiseDR_m385I.lex_m543A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' C : Value} {P : PathElems} (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    K'.openMbCount < K.openMbCount ∨
      (K'.openMbCount = K.openMbCount ∧ K'.rlFreeCount < K.rlFreeCount) := by
  induction h with
  | leafDR hk _ _ _ _ hP hrN hwP _ _ _ hm =>
      refine .inl (Value.openMbCount_adt_set_lt hk ?_)
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.openMbCount_add hrN hb hnv
      have h2 := hm.pos
      simp only [Value.openMbCount] at h1
      omega
  | step hk _ _ _ _ hR hrK₁ _ hwR _ ih =>
      obtain ⟨hb, hnv⟩ := hR.botVml
      have h1 := hwR.openMbCount_add hrK₁ hb hnv
      have h2 := hwR.rlFreeCount_add (.inr hR) hrK₁
      rcases ih with ih | ⟨ihe, ihr⟩
      · exact .inl (Value.openMbCount_adt_set_lt hk (by omega))
      · exact .inr ⟨(Value.counts_adt_set hk).2.2 (by omega), (Value.counts_adt_set hk).2.1 (by omega)⟩
  | arbLeaf _ _ _ hP hrN hwP _ _ _ hm =>
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.openMbCount_add hrN hb hnv
      have h2 := hm.pos
      simp only [Value.openMbCount] at h1 ⊢
      exact .inl (by omega)
  | arbStep _ _ _ hR hrK₁ _ hwR _ ih =>
      obtain ⟨hb, hnv⟩ := hR.botVml
      have h1 := hwR.openMbCount_add hrK₁ hb hnv
      have h2 := hwR.rlFreeCount_add (.inr hR) hrK₁
      simp only [Value.openMbCount, Value.rlFreeCount]
      rcases ih with ih | ⟨ihe, ihr⟩
      · exact .inl (by omega)
      · exact .inr ⟨by omega, by omega⟩
  | arbLeafA _ _ _ _ hP hrN hleaf hwP _ _ _ hm =>
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.openMbCount_add hrN hb hnv
      have h2 := hwP.rlFreeCount_add (.inr hP) hrN
      have h3 := hm.pos
      simp only [Value.openMbCount, Value.rlFreeCount]
      rcases hleaf with ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
      · simp only [Value.openMbCount] at h1
        exact .inl (by omega)
      · simp only [Value.openMbCount, Value.rlFreeCount] at h1 h2 h3
        exact .inr ⟨by omega, by omega⟩

/-- **The measure of a RAISE-DR step** (round m391A, R-DR1; m385I's `walkLex`): it lowers
    `openMbCount` (the leaf node `C` becomes a DMB or a VML, a header or stored-current raise creates
    no open borrow), the first component; round m543A (`arbLeafA`'s DEMOTE leaf): or it keeps
    `openMbCount` and lowers `rlFreeCount`, the second (`Value.RaiseDR_m385I.lex_m543A` at the
    anchor; both ends of the chain have holder bit `0`). -/
theorem Env.PostWalkStepRD_m385I.walkLex {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') :
    Env.WalkLex Ω' Ω := by
  obtain ⟨i, x, root, out, Q, K, K', P, C, -, hget, hQ, hrK, hwK, hrw, -, rfl, -⟩ := h
  have hbQ : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
  have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ)
  have h2 := hwK.rlFreeCount_add (.inl fun old ho => by
    obtain rfl := Read.det ho hrK
    exact hrw.holdBit_eq_m543A.symm) hrK
  rcases hrw.lex_m543A with hlt₁ | ⟨he₁, hlt₁⟩
  · exact Prod.Lex.left _ _ (Env.openMbCount_update_lt hget (by omega))
  · have h3 := Env.openMbCount_update_eq hget (show out.openMbCount = root.openMbCount by omega)
    have h4 := Env.rlFreeCount_update (out := out) hget
    unfold Env.WalkLex
    rw [h3]
    exact .right _ (.left _ _ (by omega))

/-- **The re-check premise of the rebuild**: the view of the ARL-LIFT node is below every target
    of the activated view at the derivation's index (m138 part B's `m138DB_arlLift_H`). -/
theorem Value.arlLift_H_m140D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Αn : BC.LftSet} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty}
    {v_c : Value} {vis : Bool} (L : List (LoanId × Option Lifetime))
    (hL : ∀ p ∈ L, ∃ δ ∈ Αn, BC.LftLe Γ p.2 δ)
    (hfv : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none τ_p e))
    (hcomp : BC.Compat D e (latestFuture τ_f τs_l)) :
    ∀ t, BC.SubtypeTF D Δ.toBC Γ Αn (.mutLoan β (latestFuture τ_f τs_l)) t →
      BC.Subtype D Δ.toBC Γ Αn
        (Value.shrWrap_m117C L (.activatedResLoan none τ_p e β (latestFuture τ_f τs_l)
          (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))).toBC t := by
  intro t ht
  rw [Value.shrWrap_toBC_m117C]
  have h₂ : BC.Subtype D Δ.toBC Γ Αn
      (.resLoan none τ_p e β (latestFuture τ_f τs_l)) (.mutLoan β (latestFuture τ_f τs_l)) :=
    .resLoanActivate rfl rfl (by decide) (.emptyDead rfl) hcomp hfv
  have h₃ := h₂.trans ht.toSubtype
  clear h₂ ht
  induction L with
  | nil => simpa [shrWrapTy_m117C, Value.toBC] using h₃
  | cons p L ih =>
      obtain ⟨ℓ₁, γ⟩ := p
      obtain ⟨δ, hδ, hle⟩ := hL (ℓ₁, γ) List.mem_cons_self
      exact BC.Subtype.shrWrapSubsumed_m117C hδ hle
        (ih fun p hp => hL p (List.mem_cons_of_mem _ hp))

/-- Proof-only (round m239B, repair of crates KRF and KDRN of `reports/bc3-wI-m236.md`): **a
    Dead-Right crossing at any level of the inversion of `σ ≤ τ` along the structural path `P`,
    TIED to the derivation**: at a structural prefix `P₁` the source node `σ₁` is typed `σ₁ ≤ τ₁`
    at some index `Α₁`, every replacement of `σ₁` by a node below `τ₁` at `Α₁` re-checks the whole
    (`σ' ≤ τ` at `Α`: the rebuild of the congruences above the level — Subtype-Cons-Adt, a peeled
    right layer, …), `τ₁` is well formed and valid, and below `P₁` a crossed mutable borrow is
    related to `τ₁`'s node only by Dead-Right (`BC.SubtypeTF.DeadRightAlong`). The outer level is
    `P₁ = []`, `τ₁ = τ`, `Α₁ = Α`. m234I's / m236I's `DeadRightAlongR` left `τ₁` and `Α₁` untied
    (any type and index typing the node `σ₁`): a live borrow whose current is below its promise is
    then "crossed only by Dead-Right" against a made-up dead borrow type even when the field's
    derivation types it by Subtype-MutableBorrow, and the positive branch of the dispatch (a
    DEAD-RIGHT-F there) is false; the rebuild clause is what makes it a step. -/
def BC.SubtypeTF.DeadRightAlongT_m239B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Α : BC.LftSet) (σ τ : BC.Ty) (P : BC.PathElems) : Prop :=
  ∃ (P₁ P₂ : BC.PathElems) (σ₁ τ₁ : BC.Ty) (Α₁ : BC.LftSet), P = P₁ ++ P₂ ∧
    BC.Ty.StructAt σ P₁ σ₁ ∧ BC.SubtypeTF D Δ Γ Α₁ σ₁ τ₁ ∧ τ₁.WellFormed D Δ ∧
    τ₁.ValidLifetimes Γ ∧
    (∀ w σ', BC.Ty.ReplaceAt σ P₁ σ₁ w σ' → BC.SubtypeTF D Δ Γ Α₁ w τ₁ →
      BC.SubtypeTF D Δ Γ Α σ' τ) ∧
    BC.SubtypeTF.DeadRightAlong D Δ Γ Α₁ σ₁ τ₁ P₂

/-- Proof-only (round m239B; m236I's `FoldDeadRightSomewhereR_m236I` with the tied crossing
    `BC.SubtypeTF.DeadRightAlongT_m239B`): **a Dead-Right crossing at any level of a field of ANY
    fold of the binding** — any fold read on a folded spine `Q` of `root` (crate KRF: the fold
    ABOVE the realized site's anchor), along a structural path `Q₁` of its field `k`, at any level
    of the field's typing (crate KDRN: one Subtype-Cons-Adt below the outer level). The first test
    of `Env.progress_of_siteRA_m7w3` after the outer-level one: when it holds the walk takes
    DEAD-RIGHT-F there (`Env.progress_foldDRT_m239B`); the rows `realizeRFRoute`, `realizeRFFold`,
    `arlDescent_m140D`, `actRecheckEsc` take its negation. Round m386B: also the test of the
    dispatch's no-site branch (`Env.postWalk_progress_m7w3`, crate KDR), whose row
    `candidateT_m206C` takes its negation; `realizeRFRoute` and `actRecheckEsc` are deleted. -/
def Env.FoldDeadRightSomewhereT_m239B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx)
    (root : Value) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (hk : k < vs.length) (Q₁ : PathElems) (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    vs[k].StructAlong Q₁ ∧
    BC.SubtypeTF.DeadRightAlongT_m239B D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁)

/-- Proof-only (round m247A): **the hidden-view half of (O)** (`Env.FksV2O_m140D` at a view that
    is hidden; the other half is `Call.Env.OuterCurKillStepsU_m234I`, carried to every walk state by
    `Call.Env.OuterCurKillStepsU_m234I.postWalk_m247A`; together they are (O),
    `Call.Env.outerCurKillSteps_iff_m234I`). -/
def Env.FksV2OHid_m247A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∈ Ω.hidden.toFinset ∧
    (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p

/-- (O) from its two halves (round m247A). -/
theorem Env.FksV2O_m140D.of_halves_m247A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hU : Call.Env.OuterCurKillStepsU_m234I D Δ Γ Ω) (hH : Env.FksV2OHid_m247A D Δ Γ Ω) :
    Env.FksV2O_m140D D Δ Γ Ω :=
  Call.Env.outerCurKillSteps_iff_m234I.mpr ⟨hU, hH⟩

/-- **The hidden-view half of (O) is vacuous at a well-formed state** (round m317I,
    `reports/bc3-wI-m317.md` cp. 3; ported in round m320B): its subject has `α₀` not hidden and the
    view `α` hidden, but the view is below the initial lifetime (`Env.WellFormed.view_le_init`) and
    an upper bound of a hidden lifetime is that lifetime or a hidden one
    (`Env.hctx_lftLe_hidden_up`, from `hidden_wf`), so `α₀` is hidden. -/
theorem Env.FksV2OHid_m247A.of_wf_m317I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) :
    Env.FksV2OHid_m247A D Δ Γ Ω := by
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, -, -, hα₀, hα, -⟩
  exfalso
  have hle := hwf.view_le_init hr
  rcases Env.hctx_lftLe_hidden_up hhw.right.left hle α rfl (List.mem_toFinset.mp hα) with
    h | ⟨z, hz, hzh, -⟩
  · cases h
    exact hα₀ hα
  · cases hz
    exact hα₀ (List.mem_toFinset.mpr hzh)

/-- The hidden-view half of (O) at a state with `Env.SimInvariantCore` (round m317I). -/
theorem Env.FksV2OHid_m247A.of_core_m317I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariantCore D Δ Γ Ω) : Env.FksV2OHid_m247A D Δ Γ Ω := by
  have hwfl : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.core.wellFormedAndLive
  exact Env.FksV2OHid_m247A.of_wf_m317I hwfl.toWellFormed h.hiddenWf

/-- **The former row `Env.ProgressOpen.fksOuterView_m138D` from its own premise** (round m317I;
    the row is deleted in round m320B): the walk state's `Env.SimInvariantCore` is the last
    conjunct of `Env.ProgressPremises`. -/
theorem Env.fksOuterView_of_premises_m317I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) :
    Env.FksV2OHid_m247A D Δ (Γ.endLifetimes Alpha) Ω₁ :=
  Env.FksV2OHid_m247A.of_core_m317I hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-! ### Round m322B: arm (A) of row `candidateT_m206C` (a buried trigger, direct witness) -/

/-- Proof-only (round m322B, arm (A) of `reports/bc3-wI-m318.md` cp. 4): **a trigger path `W`
    of an outer binding buried by a DIRECT landing witness**: `W` passes the field `k` of the fold
    at `Q` (on the folded spine) and goes on along `S₁ ++ S₂`; the field's declared type walks
    (`Value.StructAtD D true`) along the loan-spine prefix `S₁` of the field to a `⊥ A`, at the
    node `c` (not a `⊥` nor a VML: `0 < c.walkNodes`); no strict prefix of the `⊥`'s path
    `Q ++ field k :: S₁` is deep below `⊥` (the witness is the globally outermost one,
    `Value.BelowBotD.outermost_strict_m322B`), and `W` is not in activated content. The other
    buried case (the outermost witness anchored at a fold strictly above `Q`) is m242C's
    EX-BETWEEN. -/
def Env.CandBuriedDirect_m322B (D : BC.DeclCtx) (Ω : Env) (i : Nat) (root : Value)
    (W Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (S₁ S₂ : PathElems) (c : Value) (A : BC.Ty) : Prop :=
  Ω.curFrame.bindings.length ≤ i ∧ W = Q ++ .field k :: (S₁ ++ S₂) ∧
  root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
  (∃ v, vs[k]? = some v ∧ v.LoanSpineAlong false S₁ ∧ Read v S₁ c ∧
    ∃ (T_d : BC.TypeDecl) (τ : BC.Ty), D.HasTypeDecl T T_d ∧
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τ ∧
      Value.StructAtD D true v τ S₁ (.bot A)) ∧
  0 < c.walkNodes ∧
  (∀ L₁ Z, Q ++ .field k :: S₁ = L₁ ++ Z → Z ≠ [] → ¬ root.BelowBotD D L₁) ∧
  ¬ root.InArlArbContent W

/-- Proof-only (round m322B): **the premises of the arm-(A) `⊥` leaf not proved from the walk
    state** — for the field `v = vs[k]` and the node `c` at `S₁` of `Env.CandBuriedDirect_m322B`:
    some stored type `τ_b` of the `⊥` (`A ~ ⊥ τ_b`, `c.toBC ~ τ_b`, well formed), the BC
    forgettability of `c`'s view at its index at `inside = false` (Subtype-Bot's premise; the
    LLBCα form follows, `Forgettable.of_toBC`), the strict spine condition
    `Env.WalkSpineOkS_m30w3` (the crossed `RL(true)` hard lifetimes), and, for the written field
    `f'`, the BC field re-check (the anchor's well-formedness follows,
    `Env.SimInvariantCore.foldWfAfter_m12w3`) and the gate's crossing fact
    `Value.WalkCrossTracked`. -/
def Env.CandBotOwed_m322B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root : Value) (Q : PathElems)
    (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat)
    (S₁ : PathElems) (c : Value) (A : BC.Ty) : Prop :=
  ∀ v, vs[k]? = some v → ∃ τ_b : BC.Ty, BC.Compat D A (.bot τ_b) ∧ BC.Compat D c.toBC τ_b ∧
    BC.Ty.WellFormed D Δ.toBC τ_b ∧
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v S₁) false
      c.toBC ∧
    Env.WalkSpineOkS_m30w3 Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.field k :: S₁) ∧
    ∀ f', Write v S₁ (.bot (some c) τ_b) f' →
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ)
            (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
      Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
        (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: S₁)

/-- Proof-only (round m322B): **what row `Env.ProgressOpen.candidateT_m206C` owed at the trigger
    `⟨i, W⟩`** (until round m386B, whose row concludes any walk step `Env.PostWalkStep` at a
    current-frame subject; kept as a library definition, no reader but `.step`): a W step lowering
    `Env.WalkLex`, or — at a buried trigger of an outer binding with a direct witness (arm (A)) —
    the premises `Env.CandBotOwed_m322B` of the `⊥` leaf at that witness, from which the step is
    proved (`Env.candidateT_buried_m322B`). Weaker than the step alone. -/
def Env.CandTOwed_m322B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) (i : Nat) (root : Value) (W : PathElems) : Prop :=
  (∃ Ω₂, Env.PostWalkStepW D Δ Γ Tr Ω Ω₂ ∧ Env.WalkLex Ω₂ Ω) ∨
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (k : Nat) (S₁ S₂ : PathElems) (c : Value) (A : BC.Ty),
    Env.CandBuriedDirect_m322B D Ω i root W Q T n αs θ₀ τs vs ηs ζ φ k S₁ S₂ c A ∧
    Env.CandBotOwed_m322B D Δ Γ Tr Ω i root Q T n αs θ₀ τs vs ηs ζ φ k S₁ c A

/- Round m364A (round I1 of way I): the producer of arm (A), `Env.candidateT_buried_m322B` (an
   OUTER `⊥`-leaf W step at a buried trigger, by `Env.PostWalkStepW.of_bot_m318I`), is DELETED:
   the walk's W steps are current-frame (`Env.PostWalkStepW`'s last conjunct) and the dispatch
   refutes every outer trigger (`Env.WalkTrigSubj_m140D.outer_false_m358C`), so arm (A), which
   needs an outer binding (`Env.CandBuriedDirect_m322B`'s first conjunct), is never used
   (`Env.CandTOwed_m322B.step`). -/

/-- **Row `candidateT_m206C`'s owed fact gives the step at a current-frame trigger** (round m322B;
    round m364A: m358C's `Env.CandTOwed_m322B.cur_m358C`): the step itself; arm (A) needs an outer
    binding (`Env.CandBuriedDirect_m322B`'s first conjunct) and is refuted by `hcur`. -/
theorem Env.CandTOwed_m322B.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω : Env} {i : Nat} {root : Value} {W : PathElems}
    (h : Env.CandTOwed_m322B D Δ Γ Tr Ω i root W) (hcur : i < Ω.curFrame.bindings.length) :
    ∃ Ω₂, Env.PostWalkStepW D Δ Γ Tr Ω Ω₂ ∧ Env.WalkLex Ω₂ Ω := by
  rcases h with hs | ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, S₁, S₂, c, A, hd, -⟩
  · exact hs
  · exact absurd hd.1 (Nat.not_le.mpr hcur)

/-- A node a loan spine passes is no `⊥` and no VML: it counts for the walk. -/
theorem Value.LoanSpineAlong.walkNodes_pos_m322B {act : Bool} {c : Value} {e : PathElem}
    {S : PathElems} (h : c.LoanSpineAlong act (e :: S)) : 0 < c.walkNodes := by
  cases c with
  | bot o τ => simp [Value.LoanSpineAlong] at h
  | virtualMutLoan a b w τ l => simp [Value.LoanSpineAlong] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
  | fnPtr | ifThenElse => simp [Value.walkNodes]

/-- Proof-only (round m322B): **the buried case of `candidateT_m206C` that arm (A) does not
    take** (m242C's EX-BETWEEN): the trigger's path `W` passes the field `k` of the fold at `Q`,
    and a landing witness of `W` (the globally outermost one, in `Env.candT_buriedCases_m322B`) is
    anchored at the field `k₀` of a fold at `Q₀` strictly above `Q`. -/
def Env.CandExBetween_m322B (D : BC.DeclCtx) (root : Value) (W : PathElems) : Prop :=
  ∃ (Q Q₀ Z S S₁ S₂ : PathElems) (k k₀ : Nat) (v : Value) (τ A : BC.Ty),
    W = Q ++ .field k :: S ∧ root.FoldedSpineAlong Q ∧ Q = Q₀ ++ .field k₀ :: Z ∧
    root.TypeAnchor D (Q₀ ++ [.field k₀]) v τ ∧ W = Q₀ ++ .field k₀ :: (S₁ ++ S₂) ∧
    Value.StructAtD D true v τ S₁ (.bot A)

/-- **The buried trigger of an outer binding is in arm (A) or in EX-BETWEEN** (round m322B):
    the globally outermost landing witness (`Value.BelowBotD.outermostGlobal`) is anchored at a
    fold's field (`Value.TypeAnchor.fold_of_notArb_m322B`, the trigger being out of activated
    content); that fold is the trigger's own (arm (A): `Env.CandBuriedDirect_m322B`, its node
    counted by `Value.LoanSpineAlong.walkNodes_pos_m322B`) or strictly above it (EX-BETWEEN); it
    is not inside the trigger's field (the field's path is a loan spine, which passes no fold). -/
theorem Env.candT_buriedCases_m322B {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat} {x : String}
    {root : Value} {W : PathElems} (ht : Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hi : Ω.curFrame.bindings.length ≤ i)
    (hbb : root.BelowBotD D W) :
    (∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
      (k : Nat) (S₁ S₂ : PathElems) (c : Value) (A : BC.Ty),
      Env.CandBuriedDirect_m322B D Ω i root W Q T n αs θ₀ τs vs ηs ζ φ k S₁ S₂ c A) ∨
      Env.CandExBetween_m322B D root W := by
  have hna := ht.notArb_m208A hb hi
  obtain ⟨x', root', Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S, hW, hb', hQ, hrK, hS, -, ℓ, α₀, α,
    τ_p_0, τ_p, w, hM⟩ := ht.normal
  rw [hb] at hb'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  obtain ⟨Qa, v, τ, S₁, S₂, A, hWa, hanc, hst, hmin⟩ := hbb.outermostGlobal
  have hWa' : W = Qa ++ (S₁ ++ S₂) := by rw [hWa, List.append_assoc]
  obtain ⟨Q₀, k₀, T₀, n₀, αs, θ₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, T_d, rfl, hQ₀, hr₀, hT, hτ, hv⟩ :=
    hanc.fold_of_notArb_m322B (hWa' ▸ hna)
  have e1 : W = Q₀ ++ .field k₀ :: (S₁ ++ S₂) := by rw [hWa']; simp [List.append_assoc]
  have hdirect : Q₀ = Q → k₀ = k → S = S₁ ++ S₂ → ∃ (Q : PathElems) (T : String) (n : Nat)
      (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (S₁ S₂ : PathElems)
      (c : Value) (A : BC.Ty),
      Env.CandBuriedDirect_m322B D Ω i root W Q T n αs θ₀ τs vs ηs ζ φ k S₁ S₂ c A := by
    rintro rfl rfl rfl
    obtain ⟨rfl, rfl, -, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Value.adt.inj (Read.det hrK hr₀)
    obtain ⟨hk₀, hvk⟩ := List.getElem?_eq_some_iff.mp hv
    rw [hvk] at hS hM
    obtain ⟨c, hc₁, hc₂⟩ := hM.split
    have hN : 0 < c.walkNodes := by
      cases S₂ with
      | nil =>
          obtain rfl := Read.det hc₂ (.base rfl rfl)
          simp [Value.walkNodes]
      | cons e S₂ => exact (Value.LoanSpineAlong.read_suffix S₁ hS hc₁).walkNodes_pos_m322B
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, S₁, S₂, c, A, hi, hW, hQ₀, hr₀,
      ⟨_, hv, Value.LoanSpineAlong.prefix_m322B hS, hc₁, T_d, τ, hT, hτ, hst⟩, hN,
      fun L₁ Z hL hZ => Value.BelowBotD.outermost_strict_m322B hWa hmin
        (by rw [← hL]; simp [List.append_assoc]) hZ, hna⟩
  rcases List.append_eq_append_iff.mp (hW.symm.trans e1) with ⟨a', hQ', hR⟩ | ⟨c', hQ₀', hR⟩
  · cases a' with
    | nil =>
        simp only [List.append_nil, List.nil_append, List.cons.injEq, PathElem.field.injEq] at hQ' hR
        exact .inl (hdirect hQ' hR.1.symm hR.2)
    | cons e a'' =>
        simp only [List.cons_append, List.cons.injEq] at hR
        obtain ⟨rfl, hR⟩ := hR
        exfalso
        obtain ⟨u, hu₁, hu₂⟩ := (hQ' ▸ hr₀).split
        obtain rfl := Read.det hu₁ hrK
        obtain ⟨cf, hcf, hcf₂⟩ := Read.cons_iff.mp hu₂
        simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hcf
        subst hcf
        rw [hR] at hS
        have hsp := Value.LoanSpineAlong.read_suffix a'' hS hcf₂
        simp [Value.LoanSpineAlong] at hsp
  · cases c' with
    | nil =>
        simp only [List.append_nil, List.nil_append, List.cons.injEq, PathElem.field.injEq] at hQ₀' hR
        exact .inl (hdirect hQ₀'.symm hR.1 hR.2.symm)
    | cons e c'' =>
        simp only [List.cons_append, List.cons.injEq] at hR
        obtain ⟨rfl, -⟩ := hR
        exact .inr ⟨Q, Q₀, c'', S, S₁, S₂, k, k₀, v, τ, A, hW, hQ, hQ₀', hanc, e1, hst⟩

/-- **The rest of (R) at outer frames from `outer_mb_syn`** (round m386B; port of m381I's
    `fksRRestOuter_of_mbSyn_m381I`; round m402A: with V1's exemption-free clause the activated-content
    case, formerly the row `Env.ProgressOpen.fksRRestOuter_m323I`, is empty): a subject of
    `Env.FksV2RRestOuter_m323I` is a mutable borrow of an outer frame with `α₀` hidden (so not
    frozen, `hidden_wf`) and unprotected (so not frozen-reached), on the folded spine (a revealable
    path is one), not inside a fold hiding its chain, which `outer_mb_syn` excludes. -/
theorem Env.fksRRestOuter_of_mbSyn_m386B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hmb : Env.OuterMbSyn_m353I Γ Ω) (hhw : Env.HiddenWf Γ Ω) :
    Env.FksV2RRestOuter_m323I D Δ Γ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr _ hα hch hrev _ hout
  obtain ⟨x, root, hb, hrv⟩ := id hrev
  obtain ⟨pos, W⟩ := π_b
  have hR : Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := hr.read_of_get_m364A hb
  have hnf : α₀ ∉ Γ.frozen :=
    hhw.hidden_not_frozen_m147D α₀ (List.mem_toFinset.mp (Finset.mem_sdiff.mp hα).1)
  have hnz : α₀ ∉ Env.frz Γ Ω := fun hf => (Finset.mem_sdiff.mp hα).2 (Env.frz_subset_prot Γ Ω hf)
  rcases hmb pos x root W ℓ α₀ α τ_p_0 τ_p w hout hb hR hnf hnz with h | h
  · exact absurd (Value.RevealableAlong.foldedSpine_m140D W hrv) h
  · exact absurd (Value.InsideFoldedHidingChainAlong.toEnv hb h) hch

/-- Proof-only (round m540A): **no mutable borrow is dereferenced along `R`**. -/
def Value.NoMbAlong_m540 (v : Value) (R : PathElems) : Prop :=
  ∀ (R₁ R₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), R = R₁ ++ .deref :: R₂ → ¬ Read v R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)

/-- Proof-only (round m540A, SHIELD of `reports/bc3-wC-m536.md`, `Cleanup/Shield540.lean`): **the
    dead-node case of a walk trigger with a GOOD fold index** — `Env.TrigDeadNode_m409B` with its
    "no hidden member in the fold's LLBCα index" replaced by `BC.LftSet.Good_m536C Ω α₀` (every hidden
    member of the index is shielded for the trigger's initial lifetime `α₀`: no anchor pair ends in
    it, and it is neither `α₀` nor in `α₀`'s chain). The trigger's content is then still compared at
    `∅` (`BC.LftSet.filterLe_shield_m536C`). The old test implies this one
    (`Env.TrigDeadNode_m409B.toG_m540`); case (A) of m536C is now inside the test. -/
def Env.TrigDeadNodeG_m540 (D : BC.DeclCtx) (G : BC.LftCtx) (Ω : Env) (α₀ : Lifetime)
    (root : Value) (W : PathElems) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (_ : k < vs.length) (R : PathElems) (T_d : BC.TypeDecl) (F : BC.Ty) (β : Option Lifetime)
    (P C : BC.Ty),
    W = Q ++ .field k :: R ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧
    BC.LftSet.Good_m536C Ω α₀ (Value.alphaAt G ∅ root Q) ∧ vs[k].StructAlong R ∧
    BC.Ty.StructAt F (PathElems.toBCS R) (.mutBorrow (BC.LftVar.ofOpt β) P C) ∧ BC.LftDead G β

/-- The old dead-node test is the trivial case of the SHIELD one (round m540A). -/
theorem Env.TrigDeadNode_m409B.toG_m540 {G : BC.LftCtx} {Ω : Env} {α₀ : Lifetime} {root : Value}
    {W : PathElems} (h : Env.TrigDeadNode_m409B D G Ω.hidden root W) :
    Env.TrigDeadNodeG_m540 D G Ω α₀ root W := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, T_d, F, β, P, C, hW, hQ, hrK, hTd, hF, hnh,
    hR, hst, hβ⟩ := h
  exact ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, T_d, F, β, P, C, hW, hQ, hrK, hTd, hF,
    fun η hη hηh => absurd hηh (hnh η hη), hR, hst, hβ⟩

/-- Proof-only (round m544B, FORG-L: the loan-aware forgetting absorber of the anchor's own typing,
    classes CT-6 / CT-7 of `reports/bc3-wI-m535.md` at one level): **a forgetting stop of the field's
    own typing above (or at) the trigger, through loans**. `W` enters the field `k` of a fold (no
    anchor) on a folded spine `Q`; at a prefix `P₁` of the trigger's in-field path `R` the field's
    trans-free typing is rewritten through a node `N` typed by a FORGETTING rule (`hrule`: every
    forgettable compatible rewrite of `N` is typed at the rule's target `t₁`, as Subtype-Bot and the
    Dead-Right rules give), with the rebuild of the field (`hreb`); below `N` the first mutable borrow
    `Y` (the trigger at the latest) is reached by a forgettability-transparent path `R₁`, at a prefix
    of `R`, and the written path is hard-free. These are exactly the data of ESC-WRAP's
    `Env.progress_forgStop_m404B` (`Env.progress_trigForgL_m544`). The paths are LOAN spines
    (`Env.TrigBotAbove_m409B` and `Env.TrigDeadNodeG_m540` ask structural ones); a descent of the
    field's typing (`wdesc_m404B`) that stops at Subtype-Bot or a Dead-Right rule, or reaches the
    trigger by one, gives the data. -/
def Env.TrigForgL_m544 (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (root : Value)
    (W : PathElems) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (_ : k < vs.length) (T_d : BC.TypeDecl)
    (_ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (P₁ R₁ R₂ Z : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty) (ℓ : LoanId)
    (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    W = Q ++ .field k :: (P₁ ++ R₁ ++ Z) ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    vs[k].LoanSpineAlong false (P₁ ++ (R₁ ++ .deref :: R₂)) ∧ Read vs[k] P₁ N ∧
    BC.Forgettable D Δ.toBC G A₁ false N.toBC ∧
    (∀ N' : Value, BC.Forgettable D Δ.toBC G A₁ false N'.toBC →
      BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ.toBC G A₁ N'.toBC t₁) ∧
    (∀ u v', BC.SubtypeTF D Δ.toBC G A₁ u.toBC t₁ → Write vs[k] P₁ u v' →
      BC.SubtypeTF D Δ.toBC G (Value.alphaAt G ∅ root Q) v'.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    N.FSpine_m404B R₁ ∧ Read N R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    vs[k].HardFreeAlong_m404B (P₁ ++ R₁)

/-- Proof-only (round m544B, TOP-1: `Cleanup/Top1544.lean`): **the one-level class of a trigger at
    `W`** — `W` enters the field `k` of a fold (no anchor) on a folded spine `Q`; the fold's LLBCα
    index is good for `α₀` (`BC.LftSet.Good_m536C`: its hidden members shielded — SHIELD's case (A);
    case (B) of `reports/bc3-wC-m536.md` fails it), the field's declared type has only shielded hidden
    lifetimes (`BC.Ty.HUC_m544`: it holds when the fold's header is hidden-free, e.g. a fold at a
    visible position, its own existentials being shielded by `Env.shielded_of_spineFold_m536C`; a
    header naming a hidden lifetime the trigger's view is below needs a RAISE, class CT-L), and the
    trigger is reached in the field through structural heads, fake mutable loans, shared loans and
    conditionals (`Value.SLPathFP`: no live reservation's content, class CT-R). -/
def Env.TrigTop1_m544 (D : BC.DeclCtx) (Ω : Env) (α₀ : Lifetime) (G : BC.LftCtx) (root : Value)
    (W : PathElems) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (_ : k < vs.length) (T_d : BC.TypeDecl) (F : BC.Ty) (R : PathElems) (R' : BC.PathElems),
    W = Q ++ .field k :: R ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧
    BC.LftSet.Good_m536C Ω α₀ (Value.alphaAt G ∅ root Q) ∧ BC.Ty.HUC_m544 Ω α₀ F ∧
    vs[k].SLPathFP R R'

/-- Proof-only (round m544B): **what TOP-1 leaves: RightForget at the future loan of a reserved-loan
    type** — on the trigger's path in the field `k` of a fold, at a prefix `R₁`, the field type's
    landing image peels (`Value.WImg_m544`) to a reserved-loan type whose future loan `mut_loan ρ τ'`
    (`ρ` live) types the node there by Subtype-MutableLoan-RightForget; the landing walk passes a
    reserved-loan type only to its future TYPE, so that loan layer has no exact image and the node is
    no realizable site. Every other RightForget node of the class is a realizable site, refuted by
    `hno`. -/
def Env.Top1RFRes_m544 (D : BC.DeclCtx) (G : BC.LftCtx) (root : Value) (W : PathElems) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (_ : k < vs.length) (T_d : BC.TypeDecl) (F : BC.Ty) (R₁ Z : PathElems) (ρ : Lifetime)
    (a₀ : Option BC.LftVar) (p c τ' : BC.Ty),
    W = Q ++ .field k :: (R₁ ++ Z) ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧ BC.LftLive G ρ ∧
    Value.WImg_m544 D vs[k] F R₁ (.resLoan a₀ p c (BC.LftVar.ofOpt (some ρ)) τ')

/-- Proof-only (round m544B): **the exact remaining clause of row `candidateT_m206C` after TOP-1** at
    the trigger at `W` (`Env.candTRes_m544`): TOP-1's residue (`Env.Top1RFRes_m544`), or, at the
    trigger's innermost fold (field `k` at the folded spine `Q`, the in-field path `S`):
    * (CT-5 case (B)) its LLBCα index is not good for `α₀`;
    * (RAISE) its index is good, the trigger is reached in the field by a path through loans (round m559B:
      both recorded), and its field type at its current header has a hidden lifetime that is not shielded for
      `α₀` — only possible when the fold lies below another fold or in activated content, its header
      then not being a binding's BC view; the absorber is in a parent's typing or a type-argument raise
      (TOP-ABSORB T1 / T2, chains);
    * (CT-R) the in-field path enters a live reservation's current. -/
def Env.CandTRes_m544 (D : BC.DeclCtx) (Ω : Env) (α₀ : Lifetime) (G : BC.LftCtx) (root : Value)
    (W : PathElems) : Prop :=
  Env.Top1RFRes_m544 D G root W ∨
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (_ : k < vs.length) (S : PathElems),
    W = Q ++ .field k :: S ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    (¬ BC.LftSet.Good_m536C Ω α₀ (Value.alphaAt G ∅ root Q) ∨
      (BC.LftSet.Good_m536C Ω α₀ (Value.alphaAt G ∅ root Q) ∧ (∃ S' : BC.PathElems, vs[k].SLPathFP S S') ∧
        ∃ (T_d : BC.TypeDecl) (F : BC.Ty), D.HasTypeDecl T T_d ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧ ¬ BC.Ty.HUC_m544 Ω α₀ F) ∨
      ∃ (S₁ S₂ : PathElems) (u : Value), S = S₁ ++ .loan :: S₂ ∧ Read vs[k] S₁ u ∧ u.IsLiveRes)

/-- Proof-only (round m554B, `reports/bc3-wB-m554.md`): **what the absorber search above a bad shared
    loan leaves at a visible enclosing fold** — in the field `k` of the fold at `Q` (no anchor), at a
    prefix `P₁` of the in-field path `P₁ ++ R₂` to the loan (a path through loans), a node `N` reached
    by the field's own typing (the certificate `BC.CDC_m521B` from the fold's index) and typed there,
    after its target peels, by a forgetting rule (Subtype-Bot, a Dead-Right rule), with NO mutable
    borrow dereferenced from `N` down to the loan (`Value.FSpine_m404B`): FORG-L's DEAD-RIGHT-F needs a
    mutable borrow below the stop, and a `⊥` leaf through loans would need the stop's forgettability
    at the LLBCα index, which the certificate's index does not give. -/
def Env.ShieldBStop_m554B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (root : Value)
    (L : PathElems) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (_ : k < vs.length) (T_d : BC.TypeDecl) (F : BC.Ty) (P₁ R₂ : PathElems) (P₁' : BC.PathElems)
    (N : Value) (Α' : BC.LftSet) (t t₁ : BC.Ty),
    L = Q ++ .field k :: (P₁ ++ R₂) ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧
    vs[k].SLPathFP P₁ P₁' ∧ Read vs[k] P₁ N ∧ N.FSpine_m404B R₂ ∧
    BC.CDC_m521B D Δ.toBC G (Value.alphaAt G ∅ root Q) vs[k].toBC F P₁' N.toBC t Α' ∧
    BC.Ty.TPeel_m404B t t₁ ∧
    ((∃ A, t₁ = .bot A) ∨
      (∃ (β : Option Lifetime) (p c : BC.Ty), t₁ = .mutBorrow β p c ∧ BC.LftDead G β) ∨
      ∃ (β : Option Lifetime) (τ' : BC.Ty), t₁ = .shrBorrow β τ' ∧ BC.LftDead G β)

/-- Proof-only (round m554B): **the genuine RAISE at a visible parent** — in the field `k` of the fold at `Q`
    (no anchor), at the end `K` of a path through loans `R` (a nested fold), the field's own typing (its
    certificate from the fold's index) reaches `K` and types it, after the target peels, by a HEADER
    subtyping (Subtype-Adt, the folded comparison, Subtype-Adt-Struct): the absorber of the trigger
    below `K` can only be found under a raise of `K`'s header (CHAIN-UP, TOP-k). -/
def Env.RaiseHdr_m554B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (root : Value)
    (L : PathElems) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (_ : k < vs.length) (T_d : BC.TypeDecl) (F : BC.Ty) (R : PathElems) (R' : BC.PathElems)
    (K : Value) (Α' Α₁ : BC.LftSet) (t t₁ : BC.Ty),
    L = Q ++ .field k :: R ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧
    vs[k].SLPathFP R R' ∧ Read vs[k] R K ∧
    BC.CDC_m521B D Δ.toBC G (Value.alphaAt G ∅ root Q) vs[k].toBC F R' K.toBC t Α' ∧
    BC.Ty.TPeel_m404B t t₁ ∧ BC.SubtypeTF D Δ.toBC G Α₁ K.toBC t₁ ∧
    ((∃ (T' : String) (αs' : List (Option BC.LftVar)) (τs' : List BC.Ty), t₁ = .adt T' αs' τs') ∨
      ∃ (T' : String) (n' : Nat) (τs' υs : List BC.Ty), t₁ = .cons T' n' τs' υs)

/-- Proof-only (round m554B): **what is left of RAISE at the trigger's innermost fold `K` at `Q`**
    (`Env.candTRes_m554B`): `K`'s header names a hidden lifetime `η` not shielded for `α₀` (its
    existentials are shielded), and
    * (R-i) `K` is not in the field of a fold at a VISIBLE position reached by a visible path (it lies
      below two folds or more, or in activated content), or
    * (R-ii) the visible path from that fold's field to `K` enters a live reservation, or
    * (R-iii) that fold's own typing forgets above `K` with no mutable borrow below the stop
      (`Env.ShieldBStop_m554B`), or
    * (R-iv) that fold's own typing passes `K` by a header subtyping (`Env.RaiseHdr_m554B`: the
      genuine raise).
    At a visible parent fold every other shape has an ordered step or a realizable site
    (`Env.raiseVisS_m554B`). -/
def Env.RaiseRes_m554B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (Ω : Env) (α₀ : Lifetime)
    (root : Value) (Q : PathElems) : Prop :=
  ∃ (η : Lifetime) (K : Value), Read root Q K ∧ η ∈ K.toBC.lifetimes ∧ η ∈ Ω.hidden ∧
    ¬ Env.Shielded_m536C Ω α₀ η ∧
    ((¬ ∃ (Q₁ : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat)
        (_ : k < vs.length) (R : PathElems),
        Q = Q₁ ++ .field k :: R ∧ root.FoldedSpineAlong Q₁ ∧ root.VisibleAlong Q₁ ∧
        Read root Q₁ (.adt T n false hd τs vs ηs ζ φ) ∧ vs[k].VisibleAlong R) ∨
      (∃ (Q₁ : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat)
        (_ : k < vs.length) (R S₁ S₂ : PathElems) (u' : Value),
        Q = Q₁ ++ .field k :: R ∧ Read root Q₁ (.adt T n false hd τs vs ηs ζ φ) ∧
        R = S₁ ++ .loan :: S₂ ∧ Read vs[k] S₁ u' ∧ u'.IsLiveRes) ∨
      Env.ShieldBStop_m554B D Δ G root Q ∨ Env.RaiseHdr_m554B D Δ G root Q)

/-- Proof-only (round m554B): **RAISE at a fold of a DEAD-RIGHT-F's crossing** (DU-3 of row
    `deadRightUngated` out of TOP-1's class): `Env.RaiseRes_m554B` at the fold `Q`, or a realizable site at a
    prefix of `Q`, or TOP-1's residue at `Q` (`Env.raiseFact_m554B`). -/
def Env.RaiseResD_m554B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (Ω : Env) (α₀ : Lifetime)
    (root : Value) (Q : PathElems) : Prop :=
  Env.RaiseRes_m554B D Δ G Ω α₀ root Q ∨
    (∃ Q' Y, Q = Q' ++ Y ∧ Value.RealizableSiteRA_m135D D Δ G root Q') ∨ Env.Top1RFRes_m544 D G root Q

/-- Proof-only (round m554B): **what is left of CT-5 case (B) at a trigger at `W`** (`Env.candTRes_m554B`):
    the path crosses a visible shared loan `SL(true, ℓ, η)` at `Q₁` of a hidden `η` NOT shielded for
    `α₀` (the only way a fold index on the spine is not good, `Value.alphaAt_good_m536C`), and
    * (B-i) the loan is not in the field of a fold at a VISIBLE position reached by a visible path (it
      lies below two folds or more, or in activated content), or
    * (B-ii) the loan holds a live reservation, or
    * (B-iii) the visible path from that fold's field to the loan enters a live reservation, or
    * (B-iv) the fold's own typing forgets above the loan with no mutable borrow below the stop
      (`Env.ShieldBStop_m554B`).
    At a visible enclosing fold every other shape has an ordered step or a realizable site
    (`Env.shieldBVis_m554B`). -/
def Env.CT5BRes_m554B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (Ω : Env) (α₀ : Lifetime)
    (root : Value) (W : PathElems) : Prop :=
  ∃ (Q₁ Q₂ : PathElems) (ℓ : LoanId) (η : Lifetime) (u : Value),
    W = Q₁ ++ .loan :: Q₂ ∧ Read root Q₁ (.shrLoan true ℓ (some η) u) ∧ η ∈ Ω.hidden ∧
    ¬ Env.Shielded_m536C Ω α₀ η ∧
    ((¬ ∃ (Q : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat)
        (_ : k < vs.length) (S : PathElems),
        Q₁ = Q ++ .field k :: S ∧ root.FoldedSpineAlong Q ∧ root.VisibleAlong Q ∧
        Read root Q (.adt T n false hd τs vs ηs ζ φ) ∧ vs[k].VisibleAlong S) ∨
      u.HoldsLiveRes ∨
      (∃ (Q : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat)
        (_ : k < vs.length) (S S₁ S₂ : PathElems) (u' : Value),
        Q₁ = Q ++ .field k :: S ∧ Read root Q (.adt T n false hd τs vs ηs ζ φ) ∧
        S = S₁ ++ .loan :: S₂ ∧ Read vs[k] S₁ u' ∧ u'.IsLiveRes) ∨
      Env.ShieldBStop_m554B D Δ G root Q₁)

/-- Proof-only (round m554B): **SHIELD case (B) at a selected crossing, narrowed** (DU-5 of row
    `deadRightUngated`): the fold's index at `Q` is not good for the crossing's `α₀`, through a visible
    shared loan at `Q₁` of a hidden `η` not shielded for `α₀`, and (as `Env.CT5BRes_m554B`) the loan is not
    below a single visible fold reached by a visible path, or it or the way to it holds a live
    reservation, or the visible fold forgets above it with no mutable borrow below the stop
    (`Env.ShieldBStop_m554B`), or a realizable site lies at a prefix of the loan's position, or TOP-1's
    residue at `Q` (`Env.shieldBFact_m554B`). -/
def Env.ShieldBR_m554B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (α₀ : Lifetime) : Prop :=
  ¬ BC.LftSet.Good_m536C Ω α₀ (Value.alphaAt G ∅ root Q) ∧
  ∃ (Q₁ Q₂ : PathElems) (ℓ : LoanId) (η : Lifetime) (u : Value),
    Q = Q₁ ++ .loan :: Q₂ ∧ Read root Q₁ (.shrLoan true ℓ (some η) u) ∧ η ∈ Ω.hidden ∧
    ¬ Env.Shielded_m536C Ω α₀ η ∧
    ((¬ ∃ (Qs : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat)
        (_ : k < vs.length) (S : PathElems),
        Q₁ = Qs ++ .field k :: S ∧ root.FoldedSpineAlong Qs ∧ root.VisibleAlong Qs ∧
        Read root Qs (.adt T n false hd τs vs ηs ζ φ) ∧ vs[k].VisibleAlong S) ∨
      u.HoldsLiveRes ∨
      (∃ (Qs : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat)
        (_ : k < vs.length) (S S₁ S₂ : PathElems) (u' : Value),
        Q₁ = Qs ++ .field k :: S ∧ Read root Qs (.adt T n false hd τs vs ηs ζ φ) ∧
        S = S₁ ++ .loan :: S₂ ∧ Read vs[k] S₁ u' ∧ u'.IsLiveRes) ∨
      Env.ShieldBStop_m554B D Δ G root Q₁ ∨
      (∃ Q' Y, Q₁ = Q' ++ Y ∧ Value.RealizableSiteRA_m135D D Δ G root Q') ∨
      Env.Top1RFRes_m544 D G root Q)

/-- Proof-only (round m554B, `reports/bc3-wB-m554.md`): **the exact remaining clause of row
    `candidateT_m206C`** — `Env.CandTRes_m544` with its CT-5 disjunct (the fold's index not good)
    narrowed to `Env.CT5BRes_m554B` and its RAISE disjunct (the field type not `HUC`) narrowed to
    `Env.RaiseRes_m554B` (`Env.candTRes_m554B`). -/
def Env.CandTRes_m554B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (Ω : Env) (α₀ : Lifetime)
    (root : Value) (W : PathElems) : Prop :=
  Env.Top1RFRes_m544 D G root W ∨
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (_ : k < vs.length) (S : PathElems),
    W = Q ++ .field k :: S ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    (Env.CT5BRes_m554B D Δ G Ω α₀ root W ∨ Env.RaiseRes_m554B D Δ G Ω α₀ root Q ∨
      ∃ (S₁ S₂ : PathElems) (u : Value), S = S₁ ++ .loan :: S₂ ∧ Read vs[k] S₁ u ∧ u.IsLiveRes)

/-- Proof-only (round m559B, `reports/bc3-wB-m559.md`): **the genuine RAISE with its target named** —
    `Env.RaiseHdr_m554B`'s data with the peeled target `t₁` of the visible parent's typing at the nested fold, which
    is `HUC` for `α₀` and DEAD-GOOD (a transparent image of the parent's field type, `Env.raiseVisS_m554B`). -/
def Env.RaiseHdrVT_m559B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (Ω : Env) (α₀ : Lifetime)
    (root : Value) (L : PathElems) (t₁ : BC.Ty) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (_ : k < vs.length) (T_d : BC.TypeDecl) (F : BC.Ty) (R : PathElems) (R' : BC.PathElems)
    (K : Value) (Α' Α₁ : BC.LftSet) (t : BC.Ty),
    L = Q ++ .field k :: R ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧
    vs[k].SLPathFP R R' ∧ Read vs[k] R K ∧
    BC.CDC_m521B D Δ.toBC G (Value.alphaAt G ∅ root Q) vs[k].toBC F R' K.toBC t Α' ∧
    BC.Ty.TPeel_m404B t t₁ ∧ BC.SubtypeTF D Δ.toBC G Α₁ K.toBC t₁ ∧
    ((∃ (T' : String) (αs' : List (Option BC.LftVar)) (τs' : List BC.Ty), t₁ = .adt T' αs' τs') ∨
      ∃ (T' : String) (n' : Nat) (τs' υs : List BC.Ty), t₁ = .cons T' n' τs' υs) ∧
    BC.Ty.HUC_m544 Ω α₀ t₁ ∧ BC.Ty.DeadGood_m256A D Δ.toBC G t₁

/-- Proof-only (round m559B): `Env.RaiseHdrVT_m559B` at some target. -/
def Env.RaiseHdrV_m559B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (Ω : Env) (α₀ : Lifetime)
    (root : Value) (L : PathElems) : Prop :=
  ∃ t₁ : BC.Ty, Env.RaiseHdrVT_m559B D Δ G Ω α₀ root L t₁

/-- The named target forgotten: `Env.RaiseHdr_m554B`. -/
theorem Env.RaiseHdrV_m559B.toHdr {Δ : TyVarCtx} {G : BC.LftCtx} {Ω : Env} {α₀ : Lifetime}
    {root : Value} {L : PathElems} (h : Env.RaiseHdrV_m559B D Δ G Ω α₀ root L) :
    Env.RaiseHdr_m554B D Δ G root L := by
  obtain ⟨t₁, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, T_d, F, R, R', K, Α', Α₁, t, hL, h1, h2, h3, h4,
    h5, h6, h7, h8, h9, -, -⟩ := h
  exact ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, T_d, F, R, R', K, Α', Α₁, t, t₁, hL, h1, h2, h3, h4,
    h5, h6, h7, h8, h9⟩

/-- Proof-only (round m559B): `Env.RaiseRes_m554B` with its (R-iv) clause carrying the named target
    (`Env.RaiseHdrV_m559B`; `Env.raiseRes_m554B`). -/
def Env.RaiseResV_m559B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (Ω : Env) (α₀ : Lifetime)
    (root : Value) (Q : PathElems) : Prop :=
  ∃ (η : Lifetime) (K : Value), Read root Q K ∧ η ∈ K.toBC.lifetimes ∧ η ∈ Ω.hidden ∧
    ¬ Env.Shielded_m536C Ω α₀ η ∧
    ((¬ ∃ (Q₁ : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat)
        (_ : k < vs.length) (R : PathElems),
        Q = Q₁ ++ .field k :: R ∧ root.FoldedSpineAlong Q₁ ∧ root.VisibleAlong Q₁ ∧
        Read root Q₁ (.adt T n false hd τs vs ηs ζ φ) ∧ vs[k].VisibleAlong R) ∨
      (∃ (Q₁ : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat)
        (_ : k < vs.length) (R S₁ S₂ : PathElems) (u' : Value),
        Q = Q₁ ++ .field k :: R ∧ Read root Q₁ (.adt T n false hd τs vs ηs ζ φ) ∧
        R = S₁ ++ .loan :: S₂ ∧ Read vs[k] S₁ u' ∧ u'.IsLiveRes) ∨
      Env.ShieldBStop_m554B D Δ G root Q ∨ Env.RaiseHdrV_m559B D Δ G Ω α₀ root Q)

/-- Proof-only (round m559B, `reports/bc3-wB-m559.md`): **the low-good chain breaks above the fold at `Q₀`**
    (`Env.lgChain_m559B`) — at some level `Q₁` of the fold chain above `Q₀` (a prefix), the next fold is reached
    through the content of an activated reserved loan or borrow, or the next fold `T⟨αs, τs⟩` (at a visible path
    `R` of the field `k₁` of the fold at `Q₁`) is not node-related to any transparent subterm of that field's type:
    no `T⟨αs'', τs''⟩` reached by a transparent path of it compares with `T⟨αs, τs⟩` by Subtype-Adt with
    node-related type arguments (`BC.AdtNP_m559B`; T1 transfers low-goodness through one). -/
def Env.LGRes_m559B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (Ω : Env) (α₀ : Lifetime)
    (root : Value) (Q₀ : PathElems) : Prop :=
  ∃ (Q₁ Y : PathElems), Q₀ = Q₁ ++ Y ∧
    ((∃ (R : PathElems) (u c : Value), Y = .loan :: R ∧ Read root Q₁ u ∧ u.childAt .loan = some c ∧
        ((∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
            u = .activatedResLoan α τ_p τ_c β τ_f c) ∨
          ∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
            u = .activatedResBorrow α τ_p β τ_f c)) ∨
      ∃ (T₁ : String) (n₁ : Nat) (αs₁ : List (Option Lifetime)) (θ₁ : BC.Ty) (τs₁ : List BC.Ty)
        (vs₁ : List Value) (ηs₁ : List Lifetime) (φ₁ : Bool) (k₁ : Nat) (R Z : PathElems)
        (T_d₁ : BC.TypeDecl) (F₁ : BC.Ty) (T : String) (n : Nat) (αs : List (Option Lifetime))
        (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool)
        (T_d : BC.TypeDecl),
        Y = .field k₁ :: (R ++ Z) ∧
        Read root Q₁ (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) ∧ D.HasTypeDecl T₁ T_d₁ ∧
        (T_d₁.fieldTypesExists n₁ αs₁ τs₁ (ηs₁.map some))[k₁]? = some F₁ ∧
        Read root (Q₁ ++ .field k₁ :: R) (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
        D.HasTypeDecl T T_d ∧
        ¬ ∃ (Pg : BC.PathElems) (αs'' : List (Option Lifetime)) (τs'' : List BC.Ty),
          BC.Ty.GPath_m256A D (BC.OkS_m559B G Ω α₀) F₁ Pg (.adt T (αs''.map BC.LftVar.ofOpt) τs'') ∧
          BC.AdtNP_m559B D Δ.toBC G (BC.OkS_m559B G Ω α₀) T_d αs αs'' τs τs'')

/-- Proof-only (round m559B): `Env.RaiseResD_m554B` with RAISE's (R-iv) carrying the named target
    (`Env.RaiseResV_m559B`): what the no-step dispatch proves (`Env.raiseFact_m554B`). -/
def Env.RaiseResDV_m559B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (Ω : Env) (α₀ : Lifetime)
    (root : Value) (Q : PathElems) : Prop :=
  Env.RaiseResV_m559B D Δ G Ω α₀ root Q ∨
    (∃ Q' Y, Q = Q' ++ Y ∧ Value.RealizableSiteRA_m135D D Δ G root Q') ∨ Env.Top1RFRes_m544 D G root Q

/-- Proof-only (round m549B, CROSS-FREE-1 of `reports/bc3-wI-m545.md` R2; `reports/bc3-wB-m549.md`): **the
    one-level class of a trigger at `W`, for every crossing** — `Env.TrigTop1_m544`'s class (the trigger
    reached in the field `k` of a fold, no anchor, on the folded spine `Q`, by a path through loans,
    `Value.SLPathFP`) with the fold's index good and the field type `HUC` for EVERY hidden unprotected
    `α₀'` off the folds hiding its chain at the fold (`¬ IFHC ⟨i, Q ++ [field 0]⟩ α₀'`: the selection of
    the walk gate's FKS arm) — not only for the trigger's own `α₀`. The CROSS-FREE argument needs it at
    each selected crossing above the first absorber. At a fold at a VISIBLE position of a binding it holds
    (`Env.trigTop1X_of_vis_m549B`: the index has no hidden member, the header is hidden-free and the
    existentials are shielded for every such `α₀'`). -/
def Env.TrigTop1X_m549B (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (root : Value)
    (W : PathElems) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (_ : k < vs.length) (T_d : BC.TypeDecl) (F : BC.Ty) (R : PathElems) (R' : BC.PathElems),
    W = Q ++ .field k :: R ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧
    (∀ α₀', α₀' ∈ Ω.hidden.toFinset \ Env.prot Γ Ω →
      ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ [.field 0]⟩ α₀' →
      BC.LftSet.Good_m536C Ω α₀' (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
        BC.Ty.HUC_m544 Ω α₀' F) ∧
    vs[k].SLPathFP R R'

/-- Proof-only (round m549B, SHIELD-DR of `reports/bc3-wI-m545.md` R1 (c)): **SHIELD case (B) at a
    failing crossing** — the fold's LLBCα index is NOT good for the crossing's `α₀`
    (`BC.LftSet.Good_m536C`), so its folded spine `Q` crosses a visible shared loan `SL(true, ℓ, η)` of a
    hidden `η` that no fold at a prefix of the loan's position hides (the hiding fold is off the spine,
    crate VSG / DU5B; `Env.hidSL_remainder_m536C`). -/
def Env.ShieldB_m549B (G : BC.LftCtx) (Ω : Env) (root : Value) (Q : PathElems) (α₀ : Lifetime) :
    Prop :=
  ¬ BC.LftSet.Good_m536C Ω α₀ (Value.alphaAt G ∅ root Q) ∧
    ∃ (Q₁ Q₂ : PathElems) (ℓ : LoanId) (η : Lifetime) (u : Value), Q = Q₁ ++ .loan :: Q₂ ∧
      Read root Q₁ (.shrLoan true ℓ (some η) u) ∧ η ∈ Ω.hidden ∧
      ∀ (Qf : PathElems) (e : PathElem) (S' : PathElems) (T : String) (n : Nat)
        (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
        (ζ : Option Lifetime) (φ : Bool),
        Q₁ = Qf ++ e :: S' → Read root Qf (.adt T n false hd τs vs ηs ζ φ) → η ∉ ηs

/-- Proof-only (round m549B; `Env.OutDRRes_m497B` after R1′ and SHIELD-DR, `reports/bc3-wB-m549.md`):
    **the residue of row `deadRightUngated`**. The DEAD-RIGHT-F at the field `k` of the fold at `Q`
    writes `DMB(β, …, some C)` at `P`, at a safe location (`Env.CrossSafeF_m471B`), the fold has G_vis
    (`Env.TrigGVis_m471B … root Q`, R1′: every producer writes at a prefix of a trigger or takes the tied
    test, which now asks it), and a selected crossing `Y = MB(ℓ, α₀, α, τ_p_0, τ_p, w)` at
    `P₁` (`P = P₁ ++ deref :: P₂`) whose new content `w'` misses its promise at `∅`; then
    * (DU-5, case (B) of SHIELD) `Env.ShieldB_m549B` for `Y`'s `α₀` (was: any hidden member of the
      index, `Value.alphaAt_hiddenSL_m497B`; case (A) is empty by SHIELD), or
    * `Y`'s content is compared at `∅` (`hflt`) and
      - (R-NS: DU-8 / DU-1 / DU-2 / DU-3 / DU-4) the step is not at the outer level of the field's
        typing and `Y`'s path is not structural, or `Y`'s position has a shape of
        `Env.OutDRNSShape_m465A` with `Env.RLiveRes_m479B`, or
      - (R-LIVE: DU-3) a live node of the field type at `Y`, of a hidden `b'` not among the fold's
        existentials, in its header, with `Env.RLiveRes_m479B`.
    The former R-CR disjunct (DU-6: `¬ TrigGVis root Q`, incl. the bad dead node without its dead
    clause) is EMPTY: G_vis at the fold makes its field type dead-good
    (`Value.foldFieldDeadGoodG_m491A`), hence the dead clause at every dead node. -/
def Env.OutDRRes_m549B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Alpha : Finset Lifetime) (Ω₁ : Env) (i : Nat)
    (Ω₂ : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (_ : k < vs.length) (P : PathElems) (f' C : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω₁.bindings[i]? = some (.named x, root) ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    Ω₂ = Ω₁.update i out ∧ Read vs[k] P C ∧
    Write vs[k] P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)) f' ∧
    Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i (Q ++ .field k :: P) ∧
    Env.TrigGVis_m471B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q ∧
    ∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value) (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
      (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      P = P₁ ++ .deref :: P₂ ∧ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
      (Env.WalkGate D (Γ.endLifetimes Alpha) Tr Ω₁ i root Q α₀ α ∨
        Env.DrMemberSel_m294A (Γ.endLifetimes Alpha) Ω₁ i α₀ α) ∧
      ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w' τ_p ∧
      (Env.ShieldB_m549B (Env.hctx (Γ.endLifetimes Alpha) Ω₁) Ω₁ root Q α₀ ∨
        (BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α
            (BC.Ty.alphaS (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
              (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
              (PathElems.toBCS P₁)) = ∅ ∧
          ((¬ (vs[k].StructAlong P ∧ ∀ T_d, D.HasTypeDecl T T_d →
              ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
                BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
                  (.mutBorrow β τ'_p τ'_c)) ∧
              (¬ vs[k].StructAlong P₁ ∨
                (Env.OutDRNSShape_m465A D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
                  (BC.Ty.alphaS (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
                    (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
                    (PathElems.toBCS P₁))
                  (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ α τ_p w w' ∧
                  Env.RLiveRes_m479B D Δ (Γ.endLifetimes Alpha) Tr Ω₁ i root Q T n αs θ₀ τs vs ηs φ
                    k vs[k] T_d P₁ α τ_p w w'))) ∨
            ∃ (b : Option Lifetime) (p c : BC.Ty),
              BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁)
                (.mutBorrow b p c) ∧
              ¬ BC.LftDead (Env.hctx (Γ.endLifetimes Alpha) Ω₁) b ∧
              BC.LftGe (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α b ∧
              (∃ b', b = some b' ∧ b' ∈ Ω₁.hidden ∧ b' ∉ ηs ∧
                b' ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes ∧
                (b' = α₀ ∨ b' ∈ Env.chain Ω₁ α₀)) ∧
              Env.RLiveRes_m479B D Δ (Γ.endLifetimes Alpha) Tr Ω₁ i root Q T n αs θ₀ τs vs ηs φ k
                vs[k] T_d P₁ α τ_p w w')))

/-- Proof-only (round m554B; round m559B: R-LIVE also carries the break of the low-good chain above the fold,
    `Env.LGRes_m559B`, by T1, `Env.progress_drOuter_m440B`): **the residue of row `deadRightUngated`** — `Env.OutDRRes_m549B` with its
    DU-5 disjunct (SHIELD case (B) at the failing crossing, `Env.ShieldB_m549B`) narrowed to
    `Env.ShieldBR_m554B` (an absorber above the bad shared loan when its enclosing fold is visible,
    `Env.shieldBFact_m554B`), and its R-LIVE disjunct (DU-3: a live node of a hidden header lifetime)
    extended by `Env.RaiseResD_m554B` (RAISE at a visible parent, `Env.raiseFact_m554B`). -/
def Env.OutDRRes_m554B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Alpha : Finset Lifetime) (Ω₁ : Env) (i : Nat)
    (Ω₂ : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (_ : k < vs.length) (P : PathElems) (f' C : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω₁.bindings[i]? = some (.named x, root) ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    Ω₂ = Ω₁.update i out ∧ Read vs[k] P C ∧
    Write vs[k] P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)) f' ∧
    Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i (Q ++ .field k :: P) ∧
    Env.TrigGVis_m471B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q ∧
    ∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value) (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
      (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      P = P₁ ++ .deref :: P₂ ∧ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
      (Env.WalkGate D (Γ.endLifetimes Alpha) Tr Ω₁ i root Q α₀ α ∨
        Env.DrMemberSel_m294A (Γ.endLifetimes Alpha) Ω₁ i α₀ α) ∧
      ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w' τ_p ∧
      (Env.ShieldBR_m554B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) Ω₁ root Q α₀ ∨
        (BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α
            (BC.Ty.alphaS (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
              (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
              (PathElems.toBCS P₁)) = ∅ ∧
          ((¬ (vs[k].StructAlong P ∧ ∀ T_d, D.HasTypeDecl T T_d →
              ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
                BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
                  (.mutBorrow β τ'_p τ'_c)) ∧
              (¬ vs[k].StructAlong P₁ ∨
                (Env.OutDRNSShape_m465A D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
                  (BC.Ty.alphaS (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
                    (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
                    (PathElems.toBCS P₁))
                  (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ α τ_p w w' ∧
                  Env.RLiveRes_m479B D Δ (Γ.endLifetimes Alpha) Tr Ω₁ i root Q T n αs θ₀ τs vs ηs φ
                    k vs[k] T_d P₁ α τ_p w w'))) ∨
            ∃ (b : Option Lifetime) (p c : BC.Ty),
              BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁)
                (.mutBorrow b p c) ∧
              ¬ BC.LftDead (Env.hctx (Γ.endLifetimes Alpha) Ω₁) b ∧
              BC.LftGe (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α b ∧
              (∃ b', b = some b' ∧ b' ∈ Ω₁.hidden ∧ b' ∉ ηs ∧
                b' ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes ∧
                (b' = α₀ ∨ b' ∈ Env.chain Ω₁ α₀)) ∧
              Env.RLiveRes_m479B D Δ (Γ.endLifetimes Alpha) Tr Ω₁ i root Q T n αs θ₀ τs vs ηs φ k
                vs[k] T_d P₁ α τ_p w w' ∧
              Env.RaiseResDV_m559B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) Ω₁ α₀ root Q ∧
              Env.LGRes_m559B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) Ω₁ α₀ root Q)))

/-- A node continuing a loan spine is a walk node (round m404B). -/
theorem Value.LoanSpineAlong.walkNodes_pos_m404B {act : Bool} {N : Value} {e : PathElem}
    {P : PathElems} (h : N.LoanSpineAlong act (e :: P)) : 0 < N.walkNodes := by
  cases N with
  | bot o τ =>
      cases e with
      | _ => exact h.elim
  | virtualMutLoan a₀ a w τ_f τs =>
      cases e with
      | _ => exact h.elim
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | cyclicResBorrow | resLoan | activatedResBorrow | activatedResLoan | cyclicResLoan | box | adt
  | fnPtr | ifThenElse => simp [Value.walkNodes]

/-- **DEAD-RIGHT-F at a forgettable crossing on a dead node** (round m497B, repair R1 of
    `reports/bc3-wI-m495.md` cp. 2): a mutable borrow `Y` read at the structural path `P₁` of the
    field `k` (typed against `F` at the fold's LLBCα index `ΑK`), whose node in `F` is a DEAD
    `&b mut (p | c)` and whose BC view is forgettable at the index tracked to it (`hfB`). Either the
    field's typing crosses a Dead-Right strictly above `Y` (`BC.SubtypeTF.DeadRightAlong` along
    `P₁`, the existing shorter step), or `Y` is typed against its node by the structural outcome of
    `BC.SubtypeTF.structPath_inv`, and LLBCα Subtype-MutableBorrow-Dead-Right rewrites `Y` itself into
    `DMB(b, p, p, c, c, some Y)` (the node does NOT need `OnlyDeadRight`: `Env.FoldDeadRightAt` asks
    the value-level rule, forgettability and compatibility only): an outer-level DEAD-RIGHT-F at `P₁`,
    the field re-checked by the rebuild above `Y`. Mirrors `of_deadRightAlongN_m440B`. -/
theorem Env.FoldDeadRightAt.of_forgNode_m497B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P₁ : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP₁ : vs[k].StructAlong P₁) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrY : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {b : Option Lifetime} {p c : BC.Ty}
    (hnode : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁)
      (.mutBorrow b p c))
    (hb : BC.LftDead (Env.hctx Γ Ω) b)
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P₁)) false (.mutBorrow α τ_p w.toBC)) :
    (∃ out, Env.FoldDeadRightOuter_m440B D Δ Γ i Ω (Ω.update i out) (P₁.length + 1)
      (Q ++ .field k :: P₁)) ∨
    BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, hlen, -, hty, hvs, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hsubBC : BC.Subtype D Δ.toBC Γh ΑK vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk'
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hCto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC = .mutBorrow α τ_p w.toBC := by
    simp [Value.toBC]
  have hσY : BC.Ty.StructAt vs[k].toBC (PathElems.toBCS P₁) (.mutBorrow α τ_p w.toBC) :=
    hCto ▸ Read.structAt_toBC hrY hP₁
  rcases BC.SubtypeTF.structPath_inv hσY hfwf (hsubBC.toTransFree hD hfwf) with
      ⟨τu, hstu, hsubY, hreb⟩ | ⟨Q₁, e, Q₂, τ₁, hQe, hst₁, hnh⟩ | hdr
  swap
  · rw [hQe] at hnode
    exact absurd (hnode.prefix_structHead hst₁) hnh
  swap
  · exact .inr hdr
  cases hstu.det hnode
  left
  /- the node's well-formedness, validity, hidden liveness and anchors -/
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine P₁ hP₁⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrY⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrY)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.StructAlong.foldedSpine P₁ hP₁).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  /- the forgettability, at the LLBCα index -/
  have hret := Value.alphaS_retarget (Γ := Γh) (Α' := ΑK) (f := vs[k]) P₁ hwfk hP₁
    (fun β hβ => .inr ⟨β, hβ, .reflOld rfl⟩)
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh ΑK vs[k] P₁) false
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC := hCto ▸ hfB.change_alpha hret
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  /- the target node -/
  have hwτ₁ := hnode.wellFormed hτkwf
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwτ₁
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (hnode.allValid_wvs hτf)
  have hwY := hσY.wellFormed hfwf
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow b p c) := by
    unfold CompatType
    rw [hCto]
    exact hsubY.toSubtype.wf_compat hD hwY
  /- the new node -/
  have hxwf : (Value.deadMutBorrow b p p c c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P₁) := by
    unfold Value.WellFormed
    exact ⟨hpc, hb, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrY (.deadMutBorrow b p p c c
    (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrY hwP
  rw [hCto] at hrep
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γh ΑK f'.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    exact (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype
  have hhard : ∀ P' S y, P₁ = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅ := by
    intro P' S y hPS hy
    by_cases hS : S = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrY
      rfl
    · exact Value.StructAlong.hardInit_strict P' (hPS ▸ hP₁) hS hy
  exact ⟨out, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P₁, f', ℓ, α₀, α, τ_p_0,
    τ_p, w, b, p, c, hget, hQ, hrK, hwK, Value.StructAlong.loanSpine P₁ hP₁, hrY, hwP, hhard,
    fun _ => .mutBorrowDeadRight rfl hb (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre, rfl, Nat.lt_succ_self _, hP₁, (fun T_d' hT' hk'' => by
        cases hT.unique hT'
        exact hnode), [], by simp⟩

/-- A weaker length bound (round m440B). -/
theorem Env.FoldDeadRightOuter_m440B.mono {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    {m m' : Nat} {L₀ : PathElems} (h : Env.FoldDeadRightOuter_m440B D Δ Γ i Ω Ω' m L₀)
    (hm : m ≤ m') : Env.FoldDeadRightOuter_m440B D Δ Γ i Ω Ω' m' L₀ := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, hΩ, hlt, hS,
    hnode, hY⟩ := h
  exact ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, hΩ,
    lt_of_lt_of_le hlt hm, hS, hnode, hY⟩

/-- **The de-reservation's field re-check off the descent's stops** (round m329A; the re-check
    `hwfK'` of a `leafRes` step, arm (B) of `candidateT_m206C`, `reports/bc3-wB-m322.md` cp. 3
    item 2): at a live reservation read along a loan spine `P` of the field `k` of a fold anchor
    (`ζ = none`) of a named binding, the field's own typing is descended along `P`
    (`arlDesc_m329A`); when it reaches the reservation's Subtype-ReservedLoan-Left, the
    de-reservation `RL(false, …, ∅, …)` re-checks (its view is below every target of the flipped
    view, `Env.SimInvariantCore.deresRecheckH_m14w3`). Otherwise the descent stops at one of the
    two classes of `ArlEsc_m329A` — the exact shapes where the re-check is not derived: a
    forgetting rule at a node of `P`, a reserved-loan target at the slot (the field type keeps
    `res_loan(α', …)`, e.g. through a header argument). -/
theorem Env.SimInvariantCore.deresRecheck_m329A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q P : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
    {vis : Bool} {τs_l : List BC.Ty}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    (∀ f', Write vs[k] P (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) f' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
    ArlEsc_m329A D Δ.toBC (Env.hctx Γ Ω) vs[k] P (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hD : D.WellFormed := (hcons ▸ hc.core.wellFormedAndLive).declsWf
  obtain ⟨-, hwfK⟩ := hc.anchorFacts_m10w3 hb hQ hrK
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  rcases arlDesc_m329A hD P vs[k] hP hrN _ _ hfwf ((hfield T_d hT hk').2.toTransFree hD hfwf) with
    ⟨Αn, -, -, -, hreb⟩ | hesc
  · exact .inl fun f' hw =>
      (hreb _ f' (hc.deresRecheckH_m14w3 hk hb hQ hrK hP hrN Αn) hw).toSubtype
  · exact .inr hesc

/-- A write strictly inside a mutable borrow gives a mutable borrow, never a dead borrow. -/
theorem Write.not_dmb_of_mutBorrow_m17w3 {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
    {τ_p_0 τ_p τ'_p τ''_p τ'_c τ''_c : BC.Ty} {w y : Value} {o : Option Value} {e : PathElem}
    {Z : PathElems} :
    ¬ Write (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (e :: Z) y (.deadMutBorrow β τ'_p τ''_p τ'_c τ''_c o) := by
  intro hw
  cases hw with
  | _ => simp only [reduceCtorEq] at *

theorem m139A_foldl_acc {α : Lifetime} {acc : Finset Lifetime} {τs : List BC.Ty}
    (h : α ∈ acc) : α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction τs generalizing acc with
  | nil => exact h
  | cons τ τs ih => exact ih (Finset.mem_union.mpr (Or.inl h))

theorem m139A_foldl_get {α : Lifetime} {acc : Finset Lifetime} {τs : List BC.Ty} (i : Nat)
    (hi : i < τs.length) (h : α ∈ τs[i].lifetimes) :
    α ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction τs generalizing acc i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero =>
          exact m139A_foldl_acc (τs := τs) (acc := acc ∪ τ.lifetimes)
            (Finset.mem_union.mpr (Or.inr h))
      | succ i => exact ih i (by simpa using hi) h

/-- A structural subterm names only lifetimes of the type it is read in (round m139A; copy of the
    private `BC.Ty.StructAt.lifetimes_subset`, `Reorg/Fresh.lean`). -/
theorem m139A_structAt_lifetimes {τ u : BC.Ty} {R : BC.PathElems}
    (h : BC.Ty.StructAt τ R u) : u.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | nil => exact fun _ hx => hx
  | box _ ih => exact fun x hx => by simpa [BC.Ty.lifetimes] using ih hx
  | tuple hget _ ih =>
      intro x hx
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [BC.Ty.lifetimes]
      exact m139A_foldl_get _ hi (he ▸ ih hx)
  | cons hget _ ih =>
      intro x hx
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [BC.Ty.lifetimes]
      exact m139A_foldl_get _ hi (he ▸ ih hx)
  | mutBorrow _ ih =>
      intro x hx
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr (ih hx)

/-- The BC view of a folded value: its header's ADT type (round m139A; copy of
    `Value.toBC_adt_folded_fwv`, `Reorg/FoldDeadImage.lean`, not imported here). -/
theorem Value.toBC_adt_folded_m139A (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool) :
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC =
      .adt T (αs.map BC.LftVar.ofOpt) τs := by
  simp only [Value.toBC]
  congr 1
  induction αs with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, ← ih]
      simp

/-- **The guarded leaf condition of a VML on the derivation route, at a visible outer anchor**
    (round m139A, port of `m138DA_rfRoute_outerVisible`, `Tests/M138DAOuterScratch.lean`): at a
    named binding of an outer frame, a fold read at a VISIBLE path `Q` whose field type reads
    `mut_loan ρ τ_N` along a structural path, `ρ` not hidden by the fold: `ρ` is a lifetime of the
    fold's header (`ABS.mem_fieldTypes_lifetimes`), hence of the root's BC view, hence frozen in
    `Γ^Ω` (`outer_frozen`), i.e. frozen in `Γ` or hidden. The former part of the row
    `Env.ProgressOpen.realizeRFRoute` at visible outer anchors. Round m386B: the row is deleted
    (the dispatch reads only at current-frame bindings); kept as a library lemma, no reader. -/
theorem Env.rfRoute_outerVisible_m139A {Γ : BC.LftCtx} {Ω : Env} (hof : Env.OuterFrozen Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {ρ : Lifetime} {τ_N : BC.Ty}
    (hi : Ω.curFrame.bindings.length ≤ i) (hb : Ω.bindings[i]? = some (.named x, root))
    (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    {T_d : BC.TypeDecl} (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hst : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁)
      (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N)) (hρη : ρ ∉ ηs) :
    ρ ∈ Γ.frozen ∨ ρ ∈ Ω.hidden := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings :=
    Env.mem_outFrames_bindings_iff.mpr ⟨i, hi, hb⟩
  have h1 : ρ ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes :=
    m139A_structAt_lifetimes hst (by
      simp [BC.Ty.lifetimes, BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  have h2 : ρ ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes :=
    (ABS.mem_fieldTypes_lifetimes (T := T) (List.getElem?_eq_getElem hk') h1).resolve_right
      (by simpa using hρη)
  have h3 : ρ ∈ root.toBC.lifetimes :=
    Read.toBC_lifetimes_subset hrK hvis (by rw [Value.toBC_adt_folded_m139A]; exact h2)
  have h4 := hof x root hmem (Finset.mem_union_left _ h3)
  rw [Env.hctx_frozen] at h4
  rcases Finset.mem_union.mp h4 with h | h
  · exact .inl h
  · exact .inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h))

/-- **The enclosing-fold witness when the anchor hides `ρ`** (round m286C, `M286CClauseScratch.lean`;
    port m289A): the anchor itself is the hiding fold. -/
theorem Value.walkLeafEncl_of_anchor_m286C {Ω : Env} {root : Value} {Q P : PathElems} {T : String}
    {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} {ρ : Lifetime}
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ)) (hρη : ρ ∈ ηs) :
    root.InsideFoldedHidingChainAlong Ω (Q ++ .field k :: P) ρ :=
  ⟨Q, .field k, P, T, n, h, τs, vs, ηs, ζ, φ, rfl, hrK, .inl hρη⟩

/-- **A VML leaf's `ρ` at a VISIBLE anchor, not hidden by it, is not hidden** (round m286C,
    `M286CClauseScratch.lean`; port m289A): `ρ` is a lifetime of the root's BC view (m139A's chain
    `m139A_structAt_lifetimes`, `ABS.mem_fieldTypes_lifetimes`, `Read.toBC_lifetimes_subset`) and
    `hidden_wf`'s third conjunct keeps hidden lifetimes out of it. So the step's conjunct
    `Env.WalkLeafEncl_m286C` is vacuous there. -/
theorem Env.HiddenWf.rfRoute_visible_not_hidden_m286C {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {ρ : Lifetime} {τ_N : BC.Ty}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    {T_d : BC.TypeDecl} (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hst : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁)
      (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N)) (hρη : ρ ∉ ηs) :
    ρ ∉ Ω.hidden := by
  have h1 : ρ ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes :=
    m139A_structAt_lifetimes hst (by
      simp [BC.Ty.lifetimes, BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  have h2 : ρ ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes :=
    (ABS.mem_fieldTypes_lifetimes (T := T) (List.getElem?_eq_getElem hk') h1).resolve_right
      (by simpa using hρη)
  have h3 : ρ ∈ root.toBC.lifetimes :=
    Read.toBC_lifetimes_subset hrK hvis (by rw [Value.toBC_adt_folded_m139A]; exact h2)
  intro hh
  have he := hhw.2.2.left x root (List.mem_of_getElem? hb)
  have : ρ ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, h3⟩
  rw [he] at this
  exact absurd this (Finset.notMem_empty _)

/-- **A Dead-Right crossing of a fold field's typing at its outer level is a tied one** (round
    m409B): `Env.FoldDeadRightSomewhereT_m239B` at the level `P₁ = []` (its rebuild the reflexive
    one), with the field's typing, the field type's well-formedness and its validity read off the
    fold (as `Env.SimInvariantCore.vmlRoute_m16w3`). -/
theorem Env.foldDRT_of_outer_m409B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    (hb : Ω.bindings[i]? = some (.named x, root)) {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} (hTd : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) {R : PathElems}
    (hR : vs[k].StructAlong R)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R)) :
    Env.FoldDeadRightSomewhereT_m239B D Δ (Env.hctx Γ Ω) root := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, hlen, -, hty, hvs, hτwf⟩ := hwfK
  cases hTd.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hsubBC : BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk'
  have hFwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hTd hτs.symm hτwf k hk'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hFval := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  refine ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, T_d, hTd, hk', hQ, hrK, hR,
    [], PathElems.toBCS R, vs[k].toBC, _, Value.alphaAt Γh ∅ root Q, rfl, .nil,
    hsubBC.toTransFree hD hfwf, hFwf, hFval, fun w' σ' hrep hw' => ?_, hdr⟩
  rw [BC.Ty.ReplaceAt.nil_eq_m409B hrep]
  exact hw'

/-- **The dead-node case is refuted under DEAD-GOOD** (round m409B, DG-dispatch of
    `reports/bc3-wI-m403.md`): at a current-frame trigger `M` failing (R) (`hnt`), with no tied
    Dead-Right crossing in a fold of its binding (`hnT`, the dispatch's earlier test), whose root is an
    endable entry root of the End (`hE`, DEAD-GOOD `hdg`), `M` cannot sit where its fold field's
    declared type reads a dead mutable-borrow type (`Env.TrigDeadNode_m409B`, crate KNF's shape): the
    field type is dead-good (`Value.foldFieldDeadGood_m409B`), so `M` passes (R) or is crossed by
    Dead-Right only (`Value.deadNode_R_or_DR_m409B`), and the latter is a tied Dead-Right crossing at
    the outer level of the field (rebuild: the reflexive one). -/
theorem Env.trigDeadNode_false_m409B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ Ω₁ : Env} (hc : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁) {i : Nat}
    {x : String} {root : Value} (hb : Ω₁.bindings[i]? = some (.named x, root))
    (hcur : i < Ω₁.curFrame.bindings.length) {W : PathElems} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω₁ ⟨i, W⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hnt : ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w τ_p)
    (hnT : ¬ Env.FoldDeadRightSomewhereT_m239B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) (hE : Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x)
    (hα₀ : α₀ ∈ Ω₁.hidden.toFinset \ Env.prot (Γ.endLifetimes Alpha) Ω₁)
    (hdn : Env.TrigDeadNode_m409B D (Env.hctx (Γ.endLifetimes Alpha) Ω₁) Ω₁.hidden root W) :
    False := by
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω₁ := hcons ▸ hc.core.wellFormedAndLive
  have hhw := hc.hiddenWf
  have hD : D.WellFormed := hwfL.declsWf
  set Γh := Env.hctx (Γ.endLifetimes Alpha) Ω₁
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, T_d, F, β, P, C, rfl, hQ, hrK, hTd, hF, hnh,
    hR, hst, hβ⟩ := hdn
  have hmem : (BC.Binder.named x, root) ∈ Ω₁.bindings := List.mem_of_getElem? hb
  have hl : Ω₁.lookup i = some root := by simp [Env.lookup, hb]
  have hwfR := hwfL.bindingsWf _ hmem
  /- round m497B (P5a, CT-5): the trigger's content is compared at `∅` from the field's index -/
  have hle : BC.LftLe Γh (some a) (some α₀) := hwfL.toWellFormed.view_le_init hr
  obtain ⟨hαh, hαp⟩ := Finset.mem_sdiff.mp hα₀
  /- DEAD-GOOD at the root, then at the field's declared type -/
  have hgR := Env.DeadGoodW_m403I.root_m409B hdg hwfL hhw hb hcur hE
  have hgF := Value.foldFieldDeadGood_m409B hD hQ hrK hwfR (hhw.2.2.2 _ _ hmem)
    (Env.hiddenLive_of_lookup_hctx hl _) hgR hTd hF
  /- the field's typing, at the empty index -/
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hQ
  obtain ⟨T_d', hT', -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  cases hTd.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  obtain ⟨hkF, hFe⟩ := List.getElem?_eq_some_iff.mp hF
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hsubBC : BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk'
  have hsubTF := hsubBC.toTransFree hD hfwf
  /- the trigger, read in the field -/
  have hrW : Read root (Q ++ .field k :: R) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    cases hr with
    | base hl₀ hrW₀ =>
        simp only [hl, Option.some.injEq] at hl₀
        subst hl₀
        exact hrW₀
  obtain ⟨K', hK', hrest⟩ := Read.split hrW
  cases hK'.det hrK
  obtain ⟨c, hc', hrM⟩ := Read.cons_iff.mp hrest
  have hcv : c = vs[k] := by
    simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc'
    exact hc'.symm
  subst hcv
  /- the tied Dead-Right crossing at the outer level, from a Dead-Right crossing of the field -/
  have hT : ∀ R' : PathElems, vs[k].StructAlong R' →
      BC.SubtypeTF.DeadRightAlong D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) vs[k].toBC F
        (PathElems.toBCS R') →
      Env.FoldDeadRightSomewhereT_m239B D Δ Γh root := by
    intro R' hR' hdr
    rw [← hFe] at hdr
    exact Env.foldDRT_of_outer_m409B hwfL hb hk hQ hrK hTd hk' hR' hdr
  have hflt := BC.LftSet.filterLe_sel_m495I hhw.not_live (List.mem_toFinset.mp hαh) hαp hle
    (BC.Ty.alphaS_noHidden_m495I hhw.not_live _ vs[k].toBC (PathElems.toBCS R) hnh)
  rcases Value.deadNode_R_or_DRA_m497B (hFe ▸ hgF) hfwf (hFe ▸ hsubTF) hflt hR hrM
      (hFe ▸ hst) hβ with hR' | hdr | hdr
  · exact hnt hR'
  · have hRd : vs[k].StructAlong (R ++ [.deref]) :=
      Value.StructAlong.append hrM hR (by simp [Value.StructAlong])
    refine hnT (hT (R ++ [.deref]) hRd ?_)
    rw [PathElems.toBCS_append_m409B]
    exact hFe ▸ hdr
  · exact hnT (hT R hR (hFe ▸ hdr))

/-- **A current-frame TR trigger is a subject of the trigger cover** (round m466B): its IFR position
    is revealable, hence a pin path (`Value.RevealableAlong.pinAlong_m466B`), and, off the folds
    hiding its chain, pinnable for its chain (`Env.RevealablePath.pinnable_of_not_exempt`). -/
theorem Env.trigSubj_of_trigger_m466B {Γ : BC.LftCtx} {Ω : Env}
    (hcons : ∀ b v, (b, v) ∈ Ω.bindings → v.ConsHidesNothing) {i : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length) {W : PathElems} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω ⟨i, W⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) (hch : ¬ Ω.InsideFoldedHidingChain ⟨i, W⟩ α₀)
    (hin : Ω.InsideFoldedRevealable_m140D ⟨i, W⟩ α₀) :
    Env.TrigSubj_m466B Γ Ω ⟨i, W⟩ x root ℓ α₀ a τ_p_0 τ_p w := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  obtain ⟨hrv, -⟩ := hin.revealable
  have hpin := hrv.pinnable_of_not_exempt hcons hch
  obtain ⟨x₁, v₁, hb₁, hrev⟩ := hrv
  obtain ⟨x₂, v₂, hb₂, hal⟩ := hpin
  have hb₁' : Ω.bindings[i]? = some (.named x₁, v₁) := hb₁
  have hb₂' : Ω.bindings[i]? = some (.named x₂, v₂) := hb₂
  rw [hb] at hb₁' hb₂'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb₁' hb₂'
  obtain ⟨-, rfl⟩ := hb₁'
  obtain ⟨-, rfl⟩ := hb₂'
  obtain ⟨hh, hnp⟩ := Finset.mem_sdiff.mp hα
  exact ⟨by simp only [Env.OutsideCurFrame]; omega, hb, (EnvRead.root_iff_m380A hl).mp hr,
    hrev.pinAlong_m466B, hal, List.mem_toFinset.mp hh, hnp⟩

/-! ### Round m540A: BOT-ABOVE-L — a `⊥` of a fold's own field type above the trigger

`reports/bc3-wA-m540.md`, piece BOT-ABOVE-L of `reports/bc3-wC-m538.md` (case B of
`reports/bc3-wC-m536.md`, crate VSG-B): the field type of a fold on the trigger's folded spine reads
`⊥(τ_b)` at a structural prefix `R₀` of the trigger's path in the field crossing no mutable borrow;
below `R₀` the path is arbitrary (loans, folds, …). The step is the `⊥` leaf at `R₀`
(`Value.RaiseWrap.leafBot` with the anchor's own header, `Env.PostWalkStepW.of_bot_m318I`): it
crosses nothing, keeps the cover (`Env.OrdStep_m466B.of_fieldLeaf_m471B`) and lowers the measure. -/

theorem Value.NoMbAlong_m540.tail {v c : Value} {e : PathElem} {R : PathElems}
    (h : v.NoMbAlong_m540 (e :: R)) (hc : v.childAt e = some c) : c.NoMbAlong_m540 R :=
  fun R₁ R₂ ℓ α₀ α τ_p_0 τ_p w hR hr =>
    h (e :: R₁) R₂ ℓ α₀ α τ_p_0 τ_p w (by rw [hR]; rfl) (Read.cons_iff.mpr ⟨c, hc, hr⟩)

/-- **Along a structural path crossing no mutable borrow, the BC index and the LLBCα index are
    the starting one** (round m540A). -/
theorem Value.NoMbAlong_m540.idx {Γ : BC.LftCtx} {Α : BC.LftSet} :
    ∀ (R : PathElems) {v : Value}, v.StructAlong R → v.NoMbAlong_m540 R →
      BC.Ty.alphaS Γ Α v.toBC (PathElems.toBCS R) = Α ∧ Value.alphaAt Γ Α v R = Α
  | [], v, _, _ => ⟨by simp [PathElems.toBCS, BC.Ty.alphaS], rfl⟩
  | e :: R, v, hs, hn => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hcs⟩ := hs
              have ih := Value.NoMbAlong_m540.idx (Γ := Γ) (Α := Α) R hcs
                (hn.tail (by simpa [Value.childAt] using hc))
              simp only [Value.toBC, PathElems.toBCS, BC.Ty.alphaS, List.getElem?_map, hc,
                Option.map_some, Value.alphaAt]
              exact ih
          | var | deref | loan | cycle | bot | ifThenElse => exact hs.elim
      | box w =>
          cases e with
          | deref =>
              have ih := Value.NoMbAlong_m540.idx (Γ := Γ) (Α := Α) R (v := w) hs
                (hn.tail (by simp [Value.childAt]))
              simp only [Value.toBC, PathElems.toBCS, BC.Ty.alphaS, Value.alphaAt]
              exact ih
          | var | field _ | loan | cycle | bot | ifThenElse => exact hs.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref => exact (hn [] R ℓ α₀ α τ_p_0 τ_p w rfl (.base rfl rfl)).elim
          | var | field _ | loan | cycle | bot | ifThenElse => exact hs.elim
      | adt T n cn hd τs vs ηs ζ φ =>
          cases cn with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, hcs⟩ := hs
                  have ih := Value.NoMbAlong_m540.idx (Γ := Γ) (Α := Α) R hcs
                    (hn.tail (by simpa [Value.childAt] using hc))
                  simp only [Value.toBC, PathElems.toBCS, BC.Ty.alphaS, List.getElem?_map, hc,
                    Option.map_some, Value.alphaAt]
                  exact ih
              | var | deref | loan | cycle | bot | ifThenElse => exact hs.elim
          | false =>
              cases e with
              | var | field _ | deref | loan | cycle | bot | ifThenElse => exact hs.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
      | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot
      | fnPtr | ifThenElse => simp [Value.StructAlong] at hs

/-- **A RightForget node of a fold field's own typing, with the landing image of the field type,
    is a realizable site** (round m544B; `Env.SiteOnTrigger_m140D.noRfAbove_m404B`'s construction):
    the image peels to the loan `mut_loan ρ τ'` (`ρ` live) typing the node by
    Subtype-MutableLoan-RightForget; at a node holding no live reservation the peel is a landing-walk
    step (`BC.Ty.TPeel_m404B.toSAD_m404B`), so the exact image is `mut_loan ρ τ'`, the
    `Value.SiteRF`-shape of `Value.RealizableSiteRA_m135D` — unless the loan is the future loan of a
    reserved-loan type (`Env.Top1RFRes_m544`). -/
theorem Env.top1RFSite_m544 {Δ : TyVarCtx} {Γh : BC.LftCtx} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {T_d : BC.TypeDecl} {F : BC.Ty} (hTd : D.HasTypeDecl T T_d)
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {R₁ : PathElems} {N : Value} (hL : vs[k].LoanSpineAlong false R₁) (hrN : Read vs[k] R₁ N)
    (hnN : ¬ N.HoldsLiveRes) (hwN : 0 < N.walkNodes) {t : BC.Ty}
    (himg : Value.WImg_m544 D vs[k] F R₁ t) {ρ : Option Lifetime} {τ' : BC.Ty} {A₁ : BC.LftSet}
    (hp : BC.Ty.TPeel_m404B t (.mutLoan (BC.LftVar.ofOpt ρ) τ'))
    (hρ : ¬ BC.LftDead Γh ρ) (hk₁ : BC.SubtypeTF D Δ.toBC (Γh.killOpt ρ) A₁ N.toBC τ')
    (hf₁ : BC.Forgettable D Δ.toBC Γh A₁ true N.toBC) (Z : PathElems) :
    Value.RealizableSiteRA_m135D D Δ Γh root (Q ++ .field k :: R₁) ∨
      Env.Top1RFRes_m544 D Γh root (Q ++ .field k :: (R₁ ++ Z)) := by
  obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive Γh ρ₀ := by
    cases ρ with
    | none => exact absurd (.emptyDead rfl) hρ
    | some ρ₀ =>
        refine ⟨ρ₀, rfl, ?_⟩
        by_contra hn
        exact hρ (.dead rfl hn)
  have key : Value.StructAtD D true vs[k] F R₁ (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ') ∨
      ∃ (a₀ : Option BC.LftVar) (p c : BC.Ty),
        Value.WImg_m544 D vs[k] F R₁ (.resLoan a₀ p c (BC.LftVar.ofOpt (some ρ₀)) τ') := by
    by_cases hR : R₁ = []
    · subst hR
      cases Read.det hrN (.base rfl rfl)
      rcases BC.Ty.TPeel_m404B.toSAD_m404B hnN ((himg.1 rfl).trans_m404B hp) with h | ⟨a₀, p, c, h⟩
      · exact .inl h
      · exact .inr ⟨a₀, p, c, fun _ => h, fun h' => absurd rfl h'⟩
    · obtain ⟨X, hX, hXt⟩ := himg.2 hR
      rcases BC.Ty.TPeel_m404B.toSAD_m404B hnN (hXt.trans_m404B hp) with h | ⟨a₀, p, c, h⟩
      · left
        refine hX.endExt_m404B (fun N' hN' => ?_) (fun A hA => ?_)
        · cases Read.det hN' hrN
          exact h
        · subst hA
          cases BC.Ty.TPeel_m404B.of_bot_m404B (hXt.trans_m404B hp)
      · exact .inr ⟨a₀, p, c, fun h' => absurd h' hR, fun _ => ⟨X, hX, h⟩⟩
  rcases key with hS | ⟨a₀, p, c, hres⟩
  · left
    have hanc : root.TypeAnchor D (Q ++ [.field k]) vs[k] F :=
      ⟨Q, hQ, hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)),
        .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, none, φ, T_d, rfl, hrK, hTd, hF⟩⟩
    exact ⟨Q, R₁, k, T, n, αs, θ₀, τs, vs, ηs, none, φ, hk, F, rfl, hanc, hQ, hrK, hL,
      .inl ⟨N, ρ₀, τ', _, A₁, hS, hrN, hwN, hρl, hk₁.toSubtype, hf₁, .refl rfl⟩⟩
  · exact .inr ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, T_d, F, R₁, Z, ρ₀, a₀, p, c, τ', rfl, hrK,
      hTd, hF, hρl, hres⟩

/-- **TOP-1 at any good index typing the field** (round m603B, `reports/bc3-wB-m603.md`; the body of
    `Env.top1_m544` with the fold's LLBCα index replaced by any index `Α₀` at which the field `k` is
    typed against its declared type and which is good for `α₀`, the rebuilds lifted back to the fold's
    index by `hlift`). At a fold whose fields are typed at `∅` (`Value.FoldedFieldsLocal`, the R10.3 node
    fact) it runs at `Α₀ = ∅`, which is always good: SHIELD's case (B) does not arise there. -/
theorem Env.top1At_m603B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    (hb : Ω.bindings[i]? = some (.named x, root)) {W : PathElems} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω ⟨i, W⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hgv : Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root W)
    (hno : ∀ Q' Z, W = Q' ++ Z → ¬ Value.RealizableSiteRA_m135D D Δ (Env.hctx Γ Ω) root Q')
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {T_d : BC.TypeDecl} {F : BC.Ty} {R : PathElems} {R' : BC.PathElems}
    (hW : W = Q ++ .field k :: R) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hTd : D.HasTypeDecl T T_d) (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F)
    (hhuc : BC.Ty.HUC_m544 Ω α₀ F) (hsR : vs[k].SLPathFP R R') {Α₀ : BC.LftSet}
    (hsub0 : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α₀ vs[k].toBC F)
    (hgood : BC.LftSet.Good_m536C Ω α₀ Α₀)
    (hlift : ∀ τ, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α₀ τ F →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) τ F) :
    Env.TrigForgL_m544 D Δ (Env.hctx Γ Ω) root W ∨ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨
      Env.Top1RFRes_m544 D (Env.hctx Γ Ω) root W := by
  subst hW
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hc.hiddenWf
  have hnl := hhw.not_live
  obtain ⟨hαh, hαp⟩ := Finset.mem_sdiff.mp hα
  have hαh' : α₀ ∈ Ω.hidden := List.mem_toFinset.mp hαh
  set Γh := Env.hctx Γ Ω
  have hle : BC.LftLe Γh (some a) (some α₀) := Env.WellFormed.view_le_init hwfL.toWellFormed hr
  /- a live lifetime below the trigger's view is hidden and unshielded -/
  have hlive : ∀ b : Option Lifetime, BC.LftLe Γh b (some a) → ¬ BC.LftDead Γh b →
      (∀ y, b = some y → y ∈ Ω.hidden → Env.Shielded_m536C Ω α₀ y) → False :=
    fun b hb' hnd hsh => BC.LftLe.live_unshielded_m544 hnl hhw.2.1 hαh' hαp (.trans hb' hle) hnd hsh
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  have hwfR := hwfL.bindingsWf _ hmem
  have hgF : BC.Ty.DeadGood_m256A D Δ.toBC Γh F :=
    Value.foldFieldDeadGoodG_m491A hD hQ hrK hwfR (hhw.2.2.2 _ _ hmem)
      (Env.hiddenLive_of_lookup_hctx hl _) (hgv.fold_m491A hrK) hTd hF
  /- the field's typing at the index `Α₀` -/
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hQ
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK
  cases hTd.unique hT'
  obtain ⟨hk', hFe⟩ := List.getElem?_eq_some_iff.mp hF
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hFwf : F.WellFormed D Δ.toBC := hsub0.wf_fwd hD hfwf
  have hsubTF := hsub0.toTransFree hD hfwf
  /- the trigger, read in the field -/
  have hrW : Read root (Q ++ .field k :: R) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    cases hr with
    | base hl₀ hrW₀ =>
        simp only [hl, Option.some.injEq] at hl₀
        subst hl₀
        exact hrW₀
  obtain ⟨K', hK', hrest⟩ := Read.split hrW
  cases hK'.det hrK
  obtain ⟨c, hc', hrM⟩ := Read.cons_iff.mp hrest
  have hcv : c = vs[k] := by
    simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc'
    exact hc'.symm
  subst hcv
  have hst := hsR.read_toBC hrM
  /- no node of the path holds a live reservation -/
  have hNHLR := hsR.noHLR_m544 fun u hu => by
    cases Read.det hu hrM
    simp [Value.HoldsLiveRes]
  /- the path through loans is hard-free down to the trigger -/
  have hHF : ∀ L Z, R = L ++ Z → vs[k].HardFreeAlong_m404B L := by
    intro L Z hRL P' S y hLS hry
    by_cases hSZ : S ++ Z = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hSZ
      simp only [List.append_nil] at hRL hLS
      subst hLS hRL
      cases Read.det hry hrM
      rfl
    · exact Value.SLPathFP.hardInit_strict hsR P' (S ++ Z) (by rw [hRL, hLS, List.append_assoc])
        hSZ hry
  rcases BC.SubtypeTF.coreDesc_m509B hD (vs[k].toBC.size + 1) (F.size + 1) (Nat.lt_succ_self _)
      (Nat.lt_succ_self _) hst hfwf hsubTF with
    ⟨t, Α', c₀, hnode, -, -, -, hcdc, hreb⟩ |
    ⟨P₁, P₂, u₁, t, Α', c₀, hPe, -, hlt, hj, -, -, -, hdt, hcdc, hreb⟩
  · /- the trigger is reached -/
    obtain ⟨Pg, hgp⟩ := BC.CDC_m521B.gpath_m544 (ok := fun g => ¬ BC.LftDead Γh g) hcdc
    obtain ⟨hgA, hut⟩ := BC.CDC_m521B.good_m544 hnl hhw.2.1 rfl hcdc hhuc hgood
    have hMB : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
        BC.Ty.mutBorrow ((some a : Option Lifetime) : Option BC.LftVar) τ_p w.toBC := by
      simp only [Value.toBC]
    rw [hMB] at hnode
    obtain ⟨t₁, Α₁, hreb₁, hgp₁, htp₁, hgood₁, hcore⟩ := BC.SubtypeTF.nodeMB_m544 Ω α₀
      (fun g => ¬ BC.LftDead Γh g) (t.size + 1) (Nat.lt_succ_self _) hnode
    obtain ⟨hgA₁, hut₁⟩ := hgood₁ hgA hut
    have hgt₁ : BC.Ty.DeadGood_m256A D Δ.toBC Γh t₁ := hgF.along (hgp.append hgp₁)
    have hflt : BC.LftSet.filterLe Γh (some a) Α₁ = ∅ :=
      BC.LftSet.filterLe_shield_m536C hnl hhw.2.1 hαh' hαp hle hgA₁
    have hrebV : ∀ u v', BC.SubtypeTF D Δ.toBC Γh Α₁ u.toBC t₁ → Write vs[k] R u v' →
        BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) v'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := fun u v' hu hwv => by
      rw [hFe]
      exact hlift _ (hreb _ _ (hsR.write_toBC hrM hwv) (hreb₁ _ hu))
    rcases hcore with ⟨hf, hrule⟩ | ⟨ρ, τ', rfl, hρ, hk₁, hf₁⟩ | rfl | ⟨β, P, C, rfl, hge, hp, hcC⟩
    · /- a forgetting rule at the trigger: FORG-L at the trigger itself -/
      left
      refine ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, T_d, hk', R, [], [], [], _, Α₁, t₁, ℓ, α₀,
        some a, τ_p_0, τ_p, w, by simp, hQ, hrK, hTd, ?_, hrM, by rw [hMB]; exact hf, ?_, hrebV,
        trivial, .base rfl rfl, hHF (R ++ []) [] (by simp)⟩
      · have h := Value.LoanSpineAlong.append_m438B R hsR.loanSpine hrM (P := [.deref])
          (show w.LoanSpineAlong false [] from trivial)
        simpa using h
      · intro N' hf' hc'
        rw [hMB] at hc'
        rcases hrule with ⟨A, rfl, hcA, hwA⟩ | ⟨β, p', c', rfl, hd, hpc, hcm⟩ |
          ⟨β, τ', rfl, hd, hcm⟩
        · exact .bot rfl rfl hf' (hcA.trans hc'.symm) hwA
        · exact .mutBorrowDeadRight rfl hd hf' hpc (hc'.trans hcm)
        · exact .shrBorrowDeadRight rfl hd hf' (hc'.trans hcm)
    · /- RightForget at the trigger: a realizable site (refuted by `hno`) or the residue -/
      have himg := Value.SLPathFP.cdcImg_m544 hsR hNHLR _ (Nat.lt_succ_self _) rfl hcdc
      rw [BC.LftVar.monadLift_eq_ofOpt] at htp₁
      rcases Env.top1RFSite_m544 hk hTd hF hQ hrK hsR.loanSpine hrM (by simp [Value.HoldsLiveRes])
          (by simp [Value.walkNodes]) himg htp₁ hρ (by rw [hMB]; exact hk₁) (by rw [hMB]; exact hf₁)
          [] with h | h
      · exact absurd h (hno _ [] (by simp))
      · exact .inr (.inr (by simpa using h))
    · /- Subtype-Refl at the trigger: its view is dead (dead clause: (R)) or live (impossible) -/
      by_cases hd : BC.LftDead Γh (some a)
      · right
        left
        have hg := hgt₁.apply (P := []) (b := some a) (p := τ_p) (c := w.toBC)
          (by rw [← BC.LftVar.monadLift_eq_ofOpt]; exact .nil) hd
        exact hg
      · exact (hlive (some a) .refl hd fun y hy hh => hut₁ y (by
          simp only [BC.Ty.lifetimes]
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (BC.LftVar.mem_freeLifetimes_coe_m544 hy))) hh).elim
    · /- the congruence: a dead node passes (R), a live one is impossible -/
      by_cases hd : BC.LftDead Γh β
      · right
        left
        have hCP : BC.Subtype D Δ.toBC Γh ∅ C P := hgt₁.apply (P := []) (b := β)
          (by rw [← BC.LftVar.monadLift_eq_ofOpt]; exact .nil) hd
        rw [hflt] at hcC
        exact BC.Subtype.trans (BC.Subtype.trans hcC.toSubtype hCP) hp.toSubtype
      · exact (hlive β hge hd fun y hy hh => hut₁ y (by
          simp only [BC.Ty.lifetimes]
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (BC.LftVar.mem_freeLifetimes_coe_m544 hy))) hh).elim
  · /- a stop strictly above the trigger -/
    obtain ⟨R₁, R₂, rfl, hs₁, hrest⟩ := Value.SLPathFP.split_fwv hsR hPe
    obtain ⟨N, hrN, hNM⟩ := hrM.split
    cases BC.Ty.LoanAtFP.det_fwv hlt (hs₁.read_toBC hrN)
    have hNs := hrest hrN
    have hwN : N.toBC.WellFormed D Δ.toBC := hlt.wellFormed hfwf
    have hrebV : ∀ u v', BC.SubtypeTF D Δ.toBC Γh Α' u.toBC t → Write vs[k] R₁ u v' →
        BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) v'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := fun u v' hu hwv => by
      rw [hFe]
      exact hlift _ (hreb _ _ (hs₁.write_toBC hrN hwv) hu)
    /- a forgetting stop is a FORG-L absorber -/
    have hforg : BC.Forgettable D Δ.toBC Γh Α' false N.toBC →
        (∀ N' : Value, BC.Forgettable D Δ.toBC Γh Α' false N'.toBC →
          BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t) →
        Env.TrigForgL_m544 D Δ Γh root (Q ++ .field k :: (R₁ ++ R₂)) := by
      intro hf hrule
      rcases Value.LoanSpineAlong.firstMB_m404B R₂ N hNs.loanSpine with
        ⟨R₁', R₂', ℓ', α₀', α', τ_p_0', τ_p', w', rfl, hfs, hrY⟩ | ⟨R₁'', R₂'', u, rfl, -, hru, hlr⟩ |
        hfs
      · exact ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, T_d, hk', R₁, R₁', R₂', .deref :: R₂', N, Α',
          t, ℓ', α₀', α', τ_p_0', τ_p', w', by simp, hQ, hrK, hTd, hsR.loanSpine, hrN, hf, hrule,
          hrebV, hfs, hrY, hHF (R₁ ++ R₁') (.deref :: R₂') (by simp)⟩
      · exact absurd hlr (hNs.not_liveRes_m544 rfl hru)
      · refine ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, T_d, hk', R₁, R₂, [], [], N, Α', t, ℓ, α₀,
          some a, τ_p_0, τ_p, w, by simp, hQ, hrK, hTd, ?_, hrN, hf, hrule, hrebV, hfs, hNM,
          hHF (R₁ ++ R₂) [] (by simp)⟩
        have h := Value.LoanSpineAlong.append_m438B (R₁ ++ R₂) hsR.loanSpine hrM (P := [.deref])
          (show w.LoanSpineAlong false [] from trivial)
        simpa using h
    rcases hj with ⟨A, rfl, hbA⟩ | ⟨ρ, τ', rfl, hρ, hk₁, hf₁⟩ | ⟨hbr, hf, hcm⟩
    · obtain ⟨hf, hcA, hwA⟩ := BC.SubtypeTF.bot_premises hD hwN hbA
      exact .inl (hforg hf fun N' hf' hc' => .bot rfl rfl hf' (hcA.trans hc'.symm) hwA)
    · have hNHLR₁ : ∀ P₁ P₂ u, R₁ = P₁ ++ P₂ → Read vs[k] P₁ u → ¬ u.HoldsLiveRes :=
        fun P₁ P₂ u hP hr => hNHLR P₁ (P₂ ++ R₂) u (by rw [hP, List.append_assoc]) hr
      have himg := Value.SLPathFP.cdcImg_m544 hs₁ hNHLR₁ _ (Nat.lt_succ_self _) rfl hcdc
      have hwN : 0 < N.walkNodes := by
        by_cases hR₂ : R₂ = []
        · subst hR₂
          cases Read.det hNM (.base rfl rfl)
          simp [Value.walkNodes]
        · obtain ⟨e, R₂', rfl⟩ := List.exists_cons_of_ne_nil hR₂
          exact (Value.LoanSpineAlong.suffix_m404B R₁ hsR.loanSpine hrN).walkNodes_pos_m404B
      rcases Env.top1RFSite_m544 hk hTd hF hQ hrK hs₁.loanSpine hrN (hNHLR R₁ R₂ N rfl hrN) hwN
          himg .refl hρ hk₁ hf₁ R₂ with h | h
      · exact absurd h (hno _ R₂ (by simp))
      · exact .inr (.inr h)
    · have hwt : t.WellFormed D Δ.toBC := hdt.1 hD hFwf
      rcases hbr with ⟨β, p', c', rfl, hd⟩ | ⟨β, τ', rfl, hd⟩
      · have hpc : BC.Compat D p' c' := (BC.Ty.WellFormed.mutBorrow_iff.mp hwt).1
        exact .inl (hforg hf fun N' hf' hc' => .mutBorrowDeadRight rfl hd hf' hpc (hc'.trans hcm))
      · exact .inl (hforg hf fun N' hf' hc' => .shrBorrowDeadRight rfl hd hf' (hc'.trans hcm))

/-- **TOP-1: the first absorber of the innermost fold's own typing, one level** (round m544B; T3 of
    `reports/bc3-wI-m535.md` at one level, `Cleanup/Top1544.lean`). In the class `Env.TrigTop1_m544`
    the field's own trans-free typing is descended along the trigger's path through loans
    (`BC.SubtypeTF.coreDesc_m509B`, its certificate carrying the index). Then:
    * a stop strictly above the trigger at Subtype-Bot or a Dead-Right rule, or the trigger typed by
      one, is a FORG-L absorber (`Env.TrigForgL_m544`: the first mutable borrow below the stop is
      reached through forgettability-transparent heads — the path crosses no live reservation — and
      the path through loans is hard-free);
    * the trigger reached by the congruence at a DEAD node, or by Subtype-Refl at a dead view, passes
      (R): the field type is dead-good there (G_vis, `Value.foldFieldDeadGoodG_m491A`, along the
      certificate's transparent image `BC.CDC_m521B.gpath_m544`), and the trigger's content is
      compared at `∅` (the index stays good, `BC.CDC_m521B.good_m544`, `BC.LftSet.filterLe_shield_m536C`);
    * a LIVE node is impossible: it is below the trigger's view, hence hidden and unshielded
      (`BC.LftLe.live_unshielded_m544`), but the field type's hidden lifetimes are shielded;
    * Subtype-MutableLoan-RightForget at a live region: the certificate's target is the field type's
      landing image up to peels (`Value.SLPathFP.cdcImg_m544`), so the node is a realizable site
      (`Env.top1RFSite_m544`; `hno` refutes it) unless the loan is a reserved-loan type's future loan
      (`Env.Top1RFRes_m544`, what is left).
    Round m603B (`reports/bc3-wB-m603.md`): the body is `Env.top1At_m603B` at the fold's LLBCα index. -/
theorem Env.top1_m544 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    (hb : Ω.bindings[i]? = some (.named x, root)) {W : PathElems} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω ⟨i, W⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hgv : Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root W)
    (hno : ∀ Q' Z, W = Q' ++ Z → ¬ Value.RealizableSiteRA_m135D D Δ (Env.hctx Γ Ω) root Q')
    (hT1 : Env.TrigTop1_m544 D Ω α₀ (Env.hctx Γ Ω) root W) :
    Env.TrigForgL_m544 D Δ (Env.hctx Γ Ω) root W ∨ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨
      Env.Top1RFRes_m544 D (Env.hctx Γ Ω) root W := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, T_d, F, R, R', hW, hQ, hrK, hTd, hF, hgood,
    hhuc, hsR⟩ := hT1
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  obtain ⟨T_d', hT', -, -, -, -, -, -, hlen, -, hty, -, -⟩ :=
    Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem) hQ
  cases hTd.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  obtain ⟨hkF, hFe⟩ := List.getElem?_eq_some_iff.mp hF
  have hsub0 : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      vs[k].toBC F := by
    rw [← hFe]
    exact hty trivial k hk hkF
  exact Env.top1At_m603B hc hb hr hα hgv hno hk hW hQ hrK hTd hF hhuc hsR hsub0 hgood fun _ h => h

/-- **The one-fold class is inside TOP-1** (round m544B): an innermost fold at a VISIBLE position of a
    named binding (no fold and no activated content above it), the trigger reached in its field by a
    path through loans holding no live reservation, is in the class `Env.TrigTop1_m544`: its anchor is
    `none` and its header names no hidden lifetime (`Env.HiddenWf`: a binding's BC view names none,
    `Read.toBC_lifetimes_subset`), the visible shared loans above it are of non-hidden lifetimes (so
    its LLBCα index is good, `Value.alphaAt_good_m536C`), and its own existentials are shielded
    (`Env.shielded_of_spineFold_m536C`). So TOP-1 leaves only `Env.Top1RFRes_m544` there. -/
theorem Env.trigTop1_of_vis_m544 {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} (hb : Ω.bindings[i]? = some (.named x, root)) {Q : PathElems}
    (hQ : root.FoldedSpineAlong Q) (hvQ : root.VisibleAlong Q) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) {k : Nat}
    (hk : k < vs.length) {T_d : BC.TypeDecl} (hTd : D.HasTypeDecl T T_d) {F : BC.Ty}
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F) {R : PathElems}
    {R' : BC.PathElems} (hsR : vs[k].SLPathFP R R') {α₀ : Lifetime}
    (hch : ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ .field k :: R⟩ α₀) :
    Env.TrigTop1_m544 D Ω α₀ (Env.hctx Γ Ω) root (Q ++ .field k :: R) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hnb : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
  have hζ : ζ = none := (Value.AnchorsHidden.readNB_m540 (hhw.2.2.2 _ _ hmem) hnb hrK).1
  subst hζ
  have hnh : ∀ y ∈ root.toBC.lifetimes, y ∉ Ω.hidden := fun y hy hyh =>
    (Finset.eq_empty_iff_forall_notMem.mp (hhw.2.2.1 x root hmem)) y
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyh, hy⟩)
  have hgood : BC.LftSet.Good_m536C Ω α₀ (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.alphaAt_good_m536C hhw.not_live hhw.2.1 α₀ Q root ∅ hQ (fun β hβ => by simp at hβ)
      fun Q₁ Q₂ ℓ η u hQe hr hηh => by
        exfalso
        subst hQe
        obtain ⟨hv₁, -⟩ := (Read.visibleAlong_append hr _).mp hvQ
        have hηl : η ∈ (Value.shrLoan true ℓ (some η) u).toBC.lifetimes := by
          simp [Value.toBC, BC.Ty.lifetimes]
        exact hnh η (Read.toBC_lifetimes_subset hr hv₁ hηl) hηh
  have hhuc : BC.Ty.HUC_m544 Ω α₀ F := by
    intro y hy hyh
    rcases ABS.mem_fieldTypes_lifetimes hF hy with h | h
    · refine absurd hyh (hnh y (Read.toBC_lifetimes_subset hrK hvQ ?_))
      simp only [Value.toBC]
      rw [coe_list_ofOpt_m256A]
      exact h
    · obtain ⟨η, hη, he⟩ := List.mem_map.mp h
      cases he
      exact Env.shielded_of_spineFold_m536C hhw hb hnb hrK hη hch
  exact ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, T_d, F, R, R', rfl, hQ, hrK, hTd, hF, hgood, hhuc,
    hsR⟩

/-- **The one-fold class is inside TOP-1 with CROSS-FREE-1** (round m549B; `Env.trigTop1_of_vis_m544` for
    every hidden unprotected `α₀'` off the folds hiding its chain): at a fold at a VISIBLE position of a
    binding, its index has no hidden member and its field type's hidden lifetimes are its existentials,
    shielded for each such `α₀'` (`Env.shielded_of_spineFold_m536C`). -/
theorem Env.trigTop1X_of_vis_m549B {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} (hb : Ω.bindings[i]? = some (.named x, root)) {Q : PathElems}
    (hQ : root.FoldedSpineAlong Q) (hvQ : root.VisibleAlong Q) {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) {k : Nat}
    (hk : k < vs.length) {T_d : BC.TypeDecl} (hTd : D.HasTypeDecl T T_d) {F : BC.Ty}
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F) {R : PathElems}
    {R' : BC.PathElems} (hsR : vs[k].SLPathFP R R') :
    Env.TrigTop1X_m549B D Γ Ω i root (Q ++ .field k :: R) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hnb : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
  have hnh : ∀ y ∈ root.toBC.lifetimes, y ∉ Ω.hidden := fun y hy hyh =>
    (Finset.eq_empty_iff_forall_notMem.mp (hhw.2.2.1 x root hmem)) y
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hyh, hy⟩)
  refine ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, T_d, F, R, R', rfl, hQ, hrK, hTd, hF,
    fun α₀' _ hch => ⟨?_, ?_⟩, hsR⟩
  · exact Value.alphaAt_good_m536C hhw.not_live hhw.2.1 α₀' Q root ∅ hQ (fun β hβ => by simp at hβ)
      fun Q₁ Q₂ ℓ η u hQe hr hηh => by
        exfalso
        subst hQe
        obtain ⟨hv₁, -⟩ := (Read.visibleAlong_append hr _).mp hvQ
        have hηl : η ∈ (Value.shrLoan true ℓ (some η) u).toBC.lifetimes := by
          simp [Value.toBC, BC.Ty.lifetimes]
        exact hnh η (Read.toBC_lifetimes_subset hr hv₁ hηl) hηh
  · intro y hy hyh
    rcases ABS.mem_fieldTypes_lifetimes hF hy with h | h
    · refine absurd hyh (hnh y (Read.toBC_lifetimes_subset hrK hvQ ?_))
      simp only [Value.toBC]
      rw [coe_list_ofOpt_m256A]
      exact h
    · obtain ⟨η, hη, he⟩ := List.mem_map.mp h
      cases he
      exact Env.shielded_of_spineFold_m536C hhw hb hnb hrK hη hch

/-- **TOP-1 at an IFR trigger: the exact remaining clause** (round m544B): at a trigger at an IFR
    position, either TOP-1 applies (`Env.TrigTop1_m544`, the innermost fold's anchor being `none` by
    `Value.AnchorsHidden`, its header `some` by well-formedness, the in-field visible path a path
    through loans when it enters no live reservation, `Value.VisibleAlong.slPath_m544`) — and then
    only `Env.Top1RFRes_m544` is left (`Env.top1_m544`) — or one of the other clauses of
    `Env.CandTRes_m544` holds. -/
theorem Env.candTRes_m544 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    (hb : Ω.bindings[i]? = some (.named x, root)) {W : PathElems} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω ⟨i, W⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hin : Ω.InsideFoldedRevealable_m140D ⟨i, W⟩ α₀)
    (hgv : Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root W)
    (hno : ∀ Q' Z, W = Q' ++ Z → ¬ Value.RealizableSiteRA_m135D D Δ (Env.hctx Γ Ω) root Q')
    (hnFL : ¬ Env.TrigForgL_m544 D Δ (Env.hctx Γ Ω) root W)
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) :
    Env.CandTRes_m544 D Ω α₀ (Env.hctx Γ Ω) root W := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hc.hiddenWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  obtain ⟨x', root', Q, T, n, hd, τs, vs, ηs, ζ, φ, k, hk, S, hW, hb', hQ, -, hrK, hS, -, -⟩ :=
    hin.normal
  simp only at hW hb'
  rw [hb] at hb'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  subst hW
  have hnb : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
  have hζ : ζ = none := (Value.AnchorsHidden.readNB_m540 (hhw.2.2.2 _ _ hmem) hnb hrK).1
  subst hζ
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem) hQ
  obtain ⟨T_d, hTd, hcs, -, -, -, -, -, hlen, -⟩ := hwfK
  obtain ⟨⟨αs, θ₀⟩, rfl⟩ : ∃ h, hd = some h := by
    cases hd with
    | none => exact absurd (hcs.mpr rfl) (by simp)
    | some h => exact ⟨h, rfl⟩
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  by_cases hres : ∃ (S₁ S₂ : PathElems) (u : Value), S = S₁ ++ .loan :: S₂ ∧ Read vs[k] S₁ u ∧
      u.IsLiveRes
  · exact .inr ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, S, rfl, hQ, hrK, .inr (.inr hres)⟩
  obtain ⟨S', hsS⟩ := Value.VisibleAlong.slPath_m544 S hS fun S₁ S₂ u hSe hr hu =>
    hres ⟨S₁, S₂, u, hSe, hr, hu⟩
  by_cases hgood : BC.LftSet.Good_m536C Ω α₀ (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
  swap
  · exact .inr ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, S, rfl, hQ, hrK, .inl hgood⟩
  by_cases hhuc : BC.Ty.HUC_m544 Ω α₀ (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
  swap
  · exact .inr ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, S, rfl, hQ, hrK,
      .inr (.inl ⟨hgood, ⟨S', hsS⟩, T_d, _, hTd, List.getElem?_eq_getElem hk', hhuc⟩)⟩
  rcases Env.top1_m544 hc hb hr hα hgv hno ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, T_d, _, S, S',
      rfl, hQ, hrK, hTd, List.getElem?_eq_getElem hk', hgood, hhuc, hsS⟩ with h | h | h
  · exact absurd h hnFL
  · exact absurd h hnt
  · exact .inl h

/-- **No cover-keeping RAISE-DR step: neither RAISE-DR test holds** (round m479B, P0 of
    `reports/bc3-wI-m478.md`): the dispatcher's RAISE-DR branch tests the existence of ANY RAISE-DR
    step keeping the trigger cover; m396B's test (`Env.RaiseDRSomewhereT_m396B`, gated on the whole
    Dead-Right path) and m465A's leaf-gated test (`Env.RaiseDRLeafT_m465A`, gated strictly above the
    leaf: crates KBH, KD3C) and the multi-level test (`Env.RaiseDRChainT_m479B`, a chain of raised
    nested folds of any depth) each produce one (`of_raiseDRT_m396B`, `of_raiseDRLOrd_m479B`,
    `of_chainOrd_m479B`), and so does m480C's test with an activated-reserved-borrow anchor
    (`Env.RaiseDRArbT_m480C`, crate KA1: a fold in an ARB's content, `of_raiseDRArbOrd_m479B`), so
    the row `candidateT_m206C` is read only where none holds. -/
theorem Env.noRaiseDR_m479B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hcur : i < Ω.curFrame.bindings.length)
    (hHA : ∀ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' →
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hnR : ¬ ∃ Ω₂, Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω₂ ∧
      (Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω₂)) :
    ¬ Env.RaiseDRSomewhereT_m396B D Δ Γ Tr Ω i root ∧ ¬ Env.RaiseDRLeafT_m465A D Δ Γ Tr Ω i root ∧
      ¬ Env.RaiseDRChainT_m479B D Δ Γ Tr Ω i root ∧ ¬ Env.RaiseDRArbT_m480C D Δ Γ Tr Ω i root :=
  ⟨fun hT => hnR (Env.PostWalkStepRD_m385I.of_raiseDRT_m396B hc hb hcur hT hHA),
    fun hT => hnR (Env.PostWalkStepRD_m385I.of_raiseDRLOrd_m479B hc hb hcur hT hHA),
    fun hT => hnR (Env.PostWalkStepRD_m385I.of_chainOrd_m479B hc hb hcur hT hHA),
    fun hT => hnR (Env.PostWalkStepRD_m385I.of_raiseDRArbOrd_m479B hc hb hcur hT hHA)⟩

/-- A property of environments kept by every step of the post-phase walk (`Env.PostWalkStep`,
    any tracked family): `Env.postPhaseWalk_kit` carries it from the closing drop to the end of the
    walk. -/
def Env.WalkStable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (K : Env → Prop) : Prop :=
  ∀ (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env), Env.PostWalkStep D Δ Γ Tr Ω Ω' → K Ω → K Ω'

/-- A property of environments kept by every step of the post-phase walk **at one gate** `Tr`
    (round m139A, `reports/m138D-part-C.md` C2; `Env.WalkStableAt` of the scratch
    `Tests/M138DCScratch.lean`): `Env.postPhaseWalk_kit` carries it along the walk, whose steps
    are at the gate `fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k`. Lets the kill carries tie the gate to
    the tracked family (`Env.WalkOpen.walkCarry_m139A`). -/
def Env.WalkStableAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (K : Env → Prop) : Prop :=
  ∀ (Ω Ω' : Env), Env.PostWalkStep D Δ Γ Tr Ω Ω' → K Ω → K Ω'

/-- A property kept at every gate is kept at one. -/
theorem Env.WalkStable.toAt_m139A {Γ : BC.LftCtx} {K : Env → Prop}
    (h : Env.WalkStable D Δ Γ K) (Tr : Nat → Lifetime → Prop) : Env.WalkStableAt D Δ Γ Tr K :=
  fun Ω Ω' hs hk => h Tr Ω Ω' hs hk

/-! ### The kit's rest across a raise -/

/-- A node whose only children are its fields, `k` rewritten: a pinned mutable borrow below it is
    one of the source or one of the new field. -/
theorem Value.PmbAnchorsHiddenG.raiseField {G : Lifetime → Prop} {Kc : BC.LftCtx} {T : String}
    {n : Nat} {cons : Bool} {h h' : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {f' : Value} (hK : Value.PmbAnchorsHiddenG G Kc (.adt T n cons h τs vs ηs ζ φ))
    (hf : Value.PmbAnchorsHiddenG G Kc f') :
    Value.PmbAnchorsHiddenG G Kc (.adt T n cons h' τs' (vs.set k f') ηs ζ φ) := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hr hα
  cases Q with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e Q =>
      obtain ⟨d, hd, hdQ⟩ := Read.cons_iff.mp hr
      cases e with
      | field j =>
          simp only [Value.childAt] at hd
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem?_set_self hk, Option.some.injEq] at hd
            subst hd
            exact hf Q ℓ α₀ β τ_p_0 τ_p τ_c u hdQ hα
          · rw [List.getElem?_set_ne (Ne.symm hjk)] at hd
            exact hK (.field j :: Q) ℓ α₀ β τ_p_0 τ_p τ_c u
              (Read.cons_iff.mpr ⟨d, by simpa [Value.childAt] using hd, hdQ⟩) hα
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd

/-- `phi_fold_exists` of a folded value with a rewritten field and a raised header. -/
theorem Value.PhiFoldExistsV.raiseField {T : String} {n : Nat} {cons : Bool}
    {h h' : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {f' : Value}
    (hK : Value.PhiFoldExistsV (.adt T n cons h τs vs ηs ζ φ)) (hf : Value.PhiFoldExistsV f') :
    Value.PhiFoldExistsV (.adt T n cons h' τs' (vs.set k f') ηs ζ φ) := by
  refine Value.PhiFoldExistsV.of_node (fun T₁ n₁ c₁ h₁ τs₁ vs₁ ηs₁ ζ₁ he => ?_) ?_
  · injection he with _ _ _ _ _ _ e₇ _ e₉
    subst e₇ e₉
    exact hK [] _ _ _ _ _ _ _ _ (.base rfl rfl)
  · intro e d hd
    cases e with
    | field j =>
        simp only [Value.childAt] at hd
        by_cases hjk : j = k
        · subst hjk
          rw [List.getElem?_set_self hk, Option.some.injEq] at hd
          subst hd
          exact hf
        · rw [List.getElem?_set_ne (Ne.symm hjk)] at hd
          exact hK.child (e := .field j) (by simpa [Value.childAt] using hd)
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd

/-- The leaf node of a wrapping raise: its only child is the wrapped node. -/
theorem Value.WrapLeaf.node_childAt (lf : Value.WrapLeaf) (hw : lf.Keeps) (c : Value) :
    ∀ e d, (lf.node c).childAt e = some d → d = c := by
  intro e d hd
  cases lf with
  | bot τ_b =>
      cases e with
      | bot =>
          simp only [Value.WrapLeaf.node, Value.childAt, Option.some.injEq] at hd
          exact hd.symm
      | var | deref | loan | cycle | field | ifThenElse =>
          simp [Value.WrapLeaf.node, Value.childAt] at hd
  | vml ρ τ_N =>
      cases e with
      | loan =>
          simp only [Value.WrapLeaf.node, Value.childAt, Option.some.injEq] at hd
          exact hd.symm
      | var | deref | bot | cycle | field | ifThenElse =>
          simp [Value.WrapLeaf.node, Value.childAt] at hd
  | res => exact hw.elim
  | arl =>
      cases e with
      | loan =>
          simp only [Value.WrapLeaf.node, Value.childAt, Option.some.injEq] at hd
          exact hd.symm
      | var | deref | bot | cycle | field | ifThenElse =>
          simp [Value.WrapLeaf.node, Value.childAt] at hd

/-- The leaf node of a raise is no pinned mutable borrow. -/
theorem Value.WrapLeaf.node_ne_pinned (lf : Value.WrapLeaf) (c : Value) {ℓ : LoanId}
    {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {u : Value}
    (he : lf.node c = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) : False := by
  cases lf with
  | bot τ_b => cases he
  | vml ρ τ_N => cases he
  | res | arl => cases he

/-- The leaf node of a raise is no folded value. -/
theorem Value.WrapLeaf.node_ne_adt (lf : Value.WrapLeaf) (c : Value) {T : String} {n : Nat}
    {cons : Bool} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (he : lf.node c = .adt T n cons hdr τs vs ηs ζ φ) : False := by
  cases lf with
  | bot τ_b => cases he
  | vml ρ τ_N => cases he
  | res | arl => cases he

/-- **A raise keeps dead fold anchors** (the dead half of `Value.RaiseWrap.anchors`, with no
    premise: the leaf's anchors are its content's). -/
theorem Value.RaiseWrap.anchorsDead {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) {Γa : BC.LftCtx} :
    K.AnchorsDead Γa → K'.AnchorsDead Γa := by
  induction h with
  | leafBot hk _ _ _ _ _ hrc hwP =>
      exact fun hd => ⟨hd.1, hd.2.set (hwP.anchorsDead_of_read hrc (fun _ => trivial)
        (hd.2.get _ hk))⟩
  | leafVml hk _ _ _ _ _ hrN hwP =>
      exact fun hd => ⟨hd.1, hd.2.set (hwP.anchorsDead_of_read hrN id (hd.2.get _ hk))⟩
  | leafRes hk _ _ _ _ _ hrc hwP =>
      exact fun hd => ⟨hd.1, hd.2.set (hwP.anchorsDead_of_read hrc Value.resFlip_anchors.1
        (hd.2.get _ hk))⟩
  | leafArl hk _ _ _ _ _ hrN hwP =>
      exact fun hd => ⟨hd.1, hd.2.set (hwP.anchorsDead_of_read hrN id (hd.2.get _ hk))⟩
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ _ ih =>
      exact fun hd => ⟨hd.1, hd.2.set (hwR.anchorsDead_of_read hrK₁ ih (hd.2.get _ hk))⟩

/-- **A raise keeps the folds** up to order (a raise changes headers only, the leaf has the folds
    of its content). -/
theorem Value.RaiseWrap.folds_perm {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) : K'.folds.Perm K.folds := by
  have hset : ∀ {vs : List Value} {k : Nat} (hk : k < vs.length) {old nt f' : Value}
      {R : PathElems}, Read vs[k] R old → Write vs[k] R nt f' → nt.folds.Perm old.folds →
      (Values.folds (vs.set k f')).Perm (Values.folds vs) := by
    intro vs k hk old nt f' R hr hw hp
    obtain ⟨r, hr', hpw⟩ := hw.folds_perm
    obtain rfl := Read.det hr hr'
    have hf : f'.folds.Perm vs[k].folds :=
      (List.perm_append_right_iff _).mp (hpw.trans (hp.append_left _))
    simpa using Values.folds_set_perm (R := []) (N := []) (by simpa using hf)
      (List.getElem?_eq_getElem hk)
  induction h with
  | leafBot hk _ _ _ _ _ hrc hwP =>
      exact (hset hk hrc hwP (by simp [Value.folds])).cons _
  | leafVml hk _ _ _ _ _ hrN hwP =>
      exact (hset hk hrN hwP (by simp [Value.folds])).cons _
  | leafRes hk _ _ _ _ _ hrc hwP =>
      exact (hset hk hrc hwP (by simp [Value.folds])).cons _
  | leafArl hk _ _ _ _ _ hrN hwP =>
      exact (hset hk hrN hwP (by simp [Value.folds])).cons _
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ _ ih => exact (hset hk hrK₁ hwR ih).cons _

/-- **A raise keeps the pinned contents' dead anchors** (any guard). -/
theorem Value.RaiseWrap.pmbAnchorsHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) {G : Lifetime → Prop} {Kc : BC.LftCtx} :
    Value.PmbAnchorsHiddenG G Kc K → Value.PmbAnchorsHiddenG G Kc K' := by
  have hleaf : ∀ (lf : Value.WrapLeaf) (c : Value), lf.Keeps → Value.PmbAnchorsHiddenG G Kc c →
      Value.PmbAnchorsHiddenG G Kc (lf.node c) := fun lf c hw hc =>
    Value.PmbAnchorsHiddenG.of_children
      (fun _ _ _ _ _ _ _ he => lf.node_ne_pinned c he)
      (fun e d hd => by rw [lf.node_childAt hw c e d hd]; exact hc)
  induction h with
  | @leafBot _ _ _ _ _ _ _ _ _ _ _ k hk _ c _ τ_b _ _ _ _ _ _ hrc hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PmbAnchorsHiddenG.raiseField hk hK
        (hf.write hwP hrc (hleaf (.bot τ_b) c trivial (hf.read hrc)) fun _ _ => trivial)
  | @leafVml _ _ _ _ _ _ _ _ _ _ _ k hk _ N _ ρ τ_N _ _ _ _ _ hrN hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PmbAnchorsHiddenG.raiseField hk hK
        (hf.write hwP hrN (hleaf (.vml ρ τ_N) N trivial (hf.read hrN)) fun _ hd => hd)
  | leafRes hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PmbAnchorsHiddenG.raiseField hk hK
        (hf.write hwP hrc (Value.PmbAnchorsHiddenG.of_sameChildren
          (fun e => Value.resFlip_childAt e) (fun _ _ _ _ _ _ _ h => by cases h) (hf.read hrc))
          fun _ hd => Value.resFlip_anchors.1 hd)
  | @leafArl _ _ _ _ _ _ _ _ _ _ _ k hk _ N _ α' β' τ_p' τ_c' X _ _ _ _ _ hrN hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PmbAnchorsHiddenG.raiseField hk hK
        (hf.write hwP hrN (hleaf (.arl α' τ_p' τ_c' β' X) N trivial (hf.read hrN)) fun _ hd => hd)
  | step hk _ _ _ _ _ hrK₁ hin hwR _ _ _ ih =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PmbAnchorsHiddenG.raiseField hk hK
        (hf.write hwR hrK₁ (ih (hf.read hrK₁)) fun _ => hin.anchorsDead)

/-- **A raise keeps `phi_fold_exists`** (the raised folds keep their hidden lifetimes and `φ`; the
    leaf is no fold). -/
theorem Value.RaiseWrap.phiFoldExists {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    Value.PhiFoldExistsV K → Value.PhiFoldExistsV K' := by
  have hleaf : ∀ (lf : Value.WrapLeaf) (c : Value), lf.Keeps → Value.PhiFoldExistsV c →
      Value.PhiFoldExistsV (lf.node c) := fun lf c hw hc =>
    Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => (lf.node_ne_adt c he).elim)
      (fun e d hd => by rw [lf.node_childAt hw c e d hd]; exact hc)
  induction h with
  | @leafBot _ _ _ _ _ _ _ _ _ _ _ k hk _ c _ τ_b _ _ _ _ _ _ hrc hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK
        (hf.write hwP (hleaf (.bot τ_b) c trivial (hf.read hrc)))
  | @leafVml _ _ _ _ _ _ _ _ _ _ _ k hk _ N _ ρ τ_N _ _ _ _ _ hrN hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK
        (hf.write hwP (hleaf (.vml ρ τ_N) N trivial (hf.read hrN)))
  | leafRes hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK (hf.write hwP
        (Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he)
          fun e d hd => (hf.read hrc).child ((Value.resFlip_childAt e).symm.trans hd)))
  | @leafArl _ _ _ _ _ _ _ _ _ _ _ k hk _ N _ α' β' τ_p' τ_c' X _ _ _ _ _ hrN hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK
        (hf.write hwP (hleaf (.arl α' τ_p' τ_c' β' X) N trivial (hf.read hrN)))
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ _ ih =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK (hf.write hwR (ih (hf.read hrK₁)))

/-! ### RAISE-DR: the rest of the End-exit kit (round m391A, R-DR1) -/

/-- The dead borrow of a Dead-Right leaf has the borrow it forgets as its only child. -/
theorem Value.deadMutBorrow_childAt_m391A {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    {C : Value} : ∀ e d, (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)).childAt e = some d →
      d = C := by
  intro e d hd
  cases e with
  | bot =>
      simp only [Value.childAt, Option.some.injEq] at hd
      exact hd.symm
  | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hd

/-- **A RAISE-DR chain keeps the folds** up to order (a raise changes headers only, the dead
    borrow has the folds of the borrow it forgets). -/
theorem Value.RaiseDR_m385I.folds_perm {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' C : Value} {P : PathElems} (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) : K'.folds.Perm K.folds := by
  have hw : ∀ {v : Value} {R : PathElems} {old nt v' : Value}, Read v R old → Write v R nt v' →
      nt.folds.Perm old.folds → v'.folds.Perm v.folds := by
    intro v R old nt v' hr hwr hp
    obtain ⟨r, hr', hpw⟩ := hwr.folds_perm
    obtain rfl := Read.det hr hr'
    exact (List.perm_append_right_iff _).mp (hpw.trans (hp.append_left _))
  have hset : ∀ {vs : List Value} {k : Nat} (hk : k < vs.length) {old nt f' : Value}
      {R : PathElems}, Read vs[k] R old → Write vs[k] R nt f' → nt.folds.Perm old.folds →
      (Values.folds (vs.set k f')).Perm (Values.folds vs) := by
    intro vs k hk old nt f' R hr hwr hp
    have hf : f'.folds.Perm vs[k].folds := hw hr hwr hp
    simpa using Values.folds_set_perm (R := []) (N := []) (by simpa using hf)
      (List.getElem?_eq_getElem hk)
  induction h with
  | leafDR hk _ _ _ _ _ hrN hwP =>
      exact (hset hk hrN hwP (by simp [Value.folds])).cons _
  | step hk _ _ _ _ _ hrK₁ _ hwR _ ih => exact (hset hk hrK₁ hwR ih).cons _
  | arbLeaf _ _ _ _ hrN hwP =>
      simpa [Value.folds] using hw hrN hwP (by simp [Value.folds])
  | arbStep _ _ _ _ hrK₁ _ hwR _ ih =>
      simpa [Value.folds] using hw hrK₁ hwR ih
  | arbLeafA _ _ _ _ _ hrN hleaf hwP =>
      simpa [Value.folds] using hw hrN hwP (by rw [hleaf.folds_eq])

/-- **A RAISE-DR chain keeps the pinned contents' dead anchors** (any guard). -/
theorem Value.RaiseDR_m385I.pmbAnchorsHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' C : Value} {P : PathElems} (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C)
    {G : Lifetime → Prop} {Kc : BC.LftCtx} :
    Value.PmbAnchorsHiddenG G Kc K → Value.PmbAnchorsHiddenG G Kc K' := by
  induction h with
  | leafDR hk _ _ _ _ _ hrN hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PmbAnchorsHiddenG.raiseField hk hK (hf.write hwP hrN
        (Value.PmbAnchorsHiddenG.of_children (fun _ _ _ _ _ _ _ he => by cases he)
          (fun e d hd => by rw [Value.deadMutBorrow_childAt_m391A e d hd]; exact hf.read hrN))
        fun _ _ => trivial)
  | step hk _ _ _ _ _ hrK₁ hin hwR _ ih =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PmbAnchorsHiddenG.raiseField hk hK
        (hf.write hwR hrK₁ (ih (hf.read hrK₁)) fun _ hd => (hin.anchors hd).1)
  | arbLeaf _ _ _ _ hrN hwP =>
      intro hK
      have hf := hK.read Read.arbLoan_m428B
      refine Value.PmbAnchorsHiddenG.of_children (fun _ _ _ _ _ _ _ he => by cases he)
        fun e d hd => ?_
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact hf.write hwP hrN
            (Value.PmbAnchorsHiddenG.of_children (fun _ _ _ _ _ _ _ he => by cases he)
              (fun e d hd => by rw [Value.deadMutBorrow_childAt_m391A e d hd]; exact hf.read hrN))
            fun _ _ => trivial
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
  | arbStep _ _ _ _ hrK₁ hin hwR _ ih =>
      intro hK
      have hf := hK.read Read.arbLoan_m428B
      refine Value.PmbAnchorsHiddenG.of_children (fun _ _ _ _ _ _ _ he => by cases he)
        fun e d hd => ?_
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact hf.write hwR hrK₁ (ih (hf.read hrK₁)) fun _ hd => (hin.anchors hd).1
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
  | arbLeafA _ _ _ _ _ hrN hleaf hwP =>
      intro hK
      have hf := hK.read Read.arbLoan_m428B
      refine Value.PmbAnchorsHiddenG.of_children (fun _ _ _ _ _ _ _ he => by cases he)
        fun e d hd => ?_
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          have hC := hf.read hrN
          exact hf.write hwP hrN
            (Value.PmbAnchorsHiddenG.of_children hleaf.shape.1 fun e' x hx => by
              rcases hleaf.child hx with rfl | hx'
              · exact hC
              · exact hC.read (Read.cons_iff.mpr ⟨x, hx', .base rfl rfl⟩))
            fun _ hd => ((hleaf.actLeaf (D := D) (Δ := Δ) (Γh := Γ)).acKept hd).1
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- **A RAISE-DR chain keeps `phi_fold_exists`** (the raised folds keep their hidden lifetimes
    and `φ`; the dead borrow is no fold). -/
theorem Value.RaiseDR_m385I.phiFoldExists {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' C : Value} {P : PathElems} (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    Value.PhiFoldExistsV K → Value.PhiFoldExistsV K' := by
  induction h with
  | leafDR hk _ _ _ _ _ hrN hwP =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK (hf.write hwP
        (Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he)
          fun e d hd => by rw [Value.deadMutBorrow_childAt_m391A e d hd]; exact hf.read hrN))
  | step hk _ _ _ _ _ hrK₁ _ hwR _ ih =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK (hf.write hwR (ih (hf.read hrK₁)))
  | arbLeaf _ _ _ _ hrN hwP =>
      intro hK
      have hf := hK.read Read.arbLoan_m428B
      refine Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he)
        fun e d hd => ?_
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact hf.write hwP (Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he)
            fun e d hd => by rw [Value.deadMutBorrow_childAt_m391A e d hd]; exact hf.read hrN)
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
  | arbStep _ _ _ _ hrK₁ _ hwR _ ih =>
      intro hK
      have hf := hK.read Read.arbLoan_m428B
      refine Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he)
        fun e d hd => ?_
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact hf.write hwR (ih (hf.read hrK₁))
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
  | arbLeafA _ _ _ _ _ hrN hleaf hwP =>
      intro hK
      have hf := hK.read Read.arbLoan_m428B
      refine Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he)
        fun e d hd => ?_
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          have hC := hf.read hrN
          exact hf.write hwP (Value.PhiFoldExistsV.of_node
            (fun T n cons hdr τs vs ηs ζ he => absurd he (hleaf.shape.2 T n cons hdr τs vs ηs ζ true))
            fun e' x hx => by
              rcases hleaf.child hx with rfl | hx'
              · exact hC
              · exact hC.read (Read.cons_iff.mpr ⟨x, hx', .base rfl rfl⟩))
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- **A RAISE-DR step keeps the rest of the End-exit kit** (the new case of
    `Env.ExitKitRest.walkStable`): as the chain kind — the anchor `K` is rewritten by the chain
    into `K'`, whose folds, pinned contents' dead anchors and `phi_fold_exists` are `K`'s. -/
theorem Env.PostWalkStepRD_m385I.kitRest {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω')
    (hk : Env.ExitKitRest D Δ Γ Ω) : Env.ExitKitRest D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, K, K', P, C, -, hget, -, hrK, hwK, hrw, -, rfl, -⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q⟩ K := .base hl hrK
  have hw : EnvWrite Ω ⟨i, Q⟩ K' (Ω.update i out) := .base hl hwK rfl
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := by
    have hsw := Env.folds_swap_perm hl hrK hwK
    exact Env.hctx_eq_of_folds_perm ((List.perm_append_left_iff _).mp
      (hsw.trans (hrw.folds_perm.append_right _)))
  have hpc := hk.pmbAnchorsHidden.envRead hr
  refine ⟨hk.pmbAnchorsHidden.envWrite hw hr (by rw [hK]) (hrw.pmbAnchorsHidden hpc)
      (fun _ hd => (hrw.anchors hd).1),
    Env.PhiFoldExists.envWrite_reads hk.phiFoldExists hw fun hq => ?_⟩
  have hφK : Value.PhiFoldExistsV K :=
    fun Q' _ _ _ _ _ _ _ _ hq' => hk.phiFoldExists (π := ⟨i, Q ++ Q'⟩) (.base hl (hrK.append hq'))
  exact hrw.phiFoldExists hφK _ _ _ _ _ _ _ _ _ hq

/-- **A DEAD-RIGHT-F step keeps the rest of the End-exit kit** (round m16, w3; the former
    residue `Env.WalkOpen.deadRightKitRest`): as a leaf of the walk — the dead borrow
    `DMB(β, …, some C)` has `C` as its only child, is no pinned borrow and no fold, and keeps
    `C`'s folds and anchors. -/
theorem Env.FoldDeadRightAt.kitRest_m16w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.FoldDeadRightAt D Δ Γ i Ω Ω') (hk : Env.ExitKitRest D Δ Γ Ω) :
    Env.ExitKitRest D Δ Γ Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hkv, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrN, hwP, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) := .base hl hrK
  have hw : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
      (Ω.update i out) := .base hl hwK rfl
  have hch : ∀ e d, (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).childAt e = some d →
      d = .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro e d hd
    cases e with
    | bot =>
        simp only [Value.childAt, Option.some.injEq] at hd
        exact hd.symm
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hd
  have hfp : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ).folds.Perm
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).folds := by
    obtain ⟨r, hr', hpw⟩ := hwP.folds_perm
    obtain rfl := Read.det hrN hr'
    have hnf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
        (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).folds.Perm
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).folds := by simp [Value.folds]
    have hf : f'.folds.Perm vs[k].folds :=
      (List.perm_append_right_iff _).mp (hpw.trans (hnf.append_left _))
    have hs : (Values.folds (vs.set k f')).Perm (Values.folds vs) := by
      simpa using Values.folds_set_perm (R := []) (N := []) (by simpa using hf)
        (List.getElem?_eq_getElem hkv)
    exact hs.cons _
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := by
    have hsw := Env.folds_swap_perm hl hrK hwK
    exact Env.hctx_eq_of_folds_perm ((List.perm_append_left_iff _).mp
      (hsw.trans (hfp.append_right _)))
  have hpc := hk.pmbAnchorsHidden.envRead hr
  have hpK : ∀ {G : Lifetime → Prop} {Kc : BC.LftCtx},
      Value.PmbAnchorsHiddenG G Kc (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
      Value.PmbAnchorsHiddenG G Kc (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    fun hK' => by
      have hf := hK'.read (Read.adtField_pwc hkv)
      exact Value.PmbAnchorsHiddenG.raiseField hkv hK' (hf.write hwP hrN
        (Value.PmbAnchorsHiddenG.of_children (fun _ _ _ _ _ _ _ he => by cases he)
          (fun e d hd => by rw [hch e d hd]; exact hf.read hrN)) fun _ _ => trivial)
  have had : ∀ {Γa : BC.LftCtx},
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AnchorsDead Γa →
      (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ).AnchorsDead Γa :=
    fun hd => ⟨hd.1, hd.2.set (hwP.anchorsDead_of_read hrN (fun _ => trivial) (hd.2.get _ hkv))⟩
  refine ⟨hk.pmbAnchorsHidden.envWrite hw hr (by rw [hK]) (hpK hpc) (fun _ => had),
    Env.PhiFoldExists.envWrite_reads hk.phiFoldExists hw fun hq => ?_⟩
  have hφK : Value.PhiFoldExistsV (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) :=
    fun Q' _ _ _ _ _ _ _ _ hq' => hk.phiFoldExists (π := ⟨i, Q ++ Q'⟩) (.base hl (hrK.append hq'))
  have hf := hφK.read (Read.adtField_pwc hkv)
  exact Value.PhiFoldExistsV.raiseField hkv hφK (hf.write hwP
    (Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he)
      fun e d hd => by rw [hch e d hd]; exact hf.read hrN)) _ _ _ _ _ _ _ _ _ hq

/-! ### ARL-LIFT: the measure and the rest of the End-exit kit (round m141A, W4b) -/

theorem Value.arlLift_folds_m140D (α' : Option Lifetime) (τ_p' τ_c' : BC.Ty)
    (β' : Option Lifetime) (X : BC.Ty) (N : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)).folds = N.folds
  | [] => by simp [Value.shrWrap_m117C, Value.folds]
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.folds]
      exact Value.arlLift_folds_m140D α' τ_p' τ_c' β' X N L

theorem Value.arlLift_pmb_m140D {G : Lifetime → Prop} {Kc : BC.LftCtx} (α' : Option Lifetime)
    (τ_p' τ_c' : BC.Ty) (β' : Option Lifetime) (X : BC.Ty) {N : Value}
    (hN : Value.PmbAnchorsHiddenG G Kc N) :
    ∀ L : List (LoanId × Option Lifetime), Value.PmbAnchorsHiddenG G Kc
      (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N))
  | [] => Value.PmbAnchorsHiddenG.of_children (fun _ _ _ _ _ _ _ he => by
        simp [Value.shrWrap_m117C] at he)
      (fun e d hd => by
        cases e with
        | loan =>
            simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hd
            exact hd ▸ hN
        | var | deref | bot | cycle | field | ifThenElse =>
            simp [Value.shrWrap_m117C, Value.childAt] at hd)
  | (ℓ, γ) :: L => Value.PmbAnchorsHiddenG.of_children (fun _ _ _ _ _ _ _ he => by
        simp [Value.shrWrap_m117C] at he)
      (fun e d hd => by
        cases e with
        | loan =>
            simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hd
            exact hd ▸ Value.arlLift_pmb_m140D α' τ_p' τ_c' β' X hN L
        | var | deref | bot | cycle | field | ifThenElse =>
            simp [Value.shrWrap_m117C, Value.childAt] at hd)

theorem Value.arlLift_phi_m140D (α' : Option Lifetime) (τ_p' τ_c' : BC.Ty)
    (β' : Option Lifetime) (X : BC.Ty) {N : Value} (hN : Value.PhiFoldExistsV N) :
    ∀ L : List (LoanId × Option Lifetime), Value.PhiFoldExistsV
      (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N))
  | [] => Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by
        simp [Value.shrWrap_m117C] at he)
      (fun e d hd => by
        cases e with
        | loan =>
            simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hd
            exact hd ▸ hN
        | var | deref | bot | cycle | field | ifThenElse =>
            simp [Value.shrWrap_m117C, Value.childAt] at hd)
  | (ℓ, γ) :: L => Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by
        simp [Value.shrWrap_m117C] at he)
      (fun e d hd => by
        cases e with
        | loan =>
            simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hd
            exact hd ▸ Value.arlLift_phi_m140D α' τ_p' τ_c' β' X hN L
        | var | deref | bot | cycle | field | ifThenElse =>
            simp [Value.shrWrap_m117C, Value.childAt] at hd)

/-- **An ARL-LIFT step keeps the rest of the End-exit kit** (the new case of
    `Env.ExitKitRest.walkStable`). -/
theorem Env.PostWalkStepAL_m140D.kitRest {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω')
    (hk : Env.ExitKitRest D Δ Γ Ω) : Env.ExitKitRest D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkk, P, N, L, α', β', τ_p', τ_c',
    X, f', -, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, -, -, -, rfl, -⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hw : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have hfolds : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).folds.Perm
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).folds := by
    obtain ⟨r, hr', hpw⟩ := hwP.folds_perm
    obtain rfl := Read.det hrN hr'
    have hf : f'.folds.Perm vs[k].folds :=
      (List.perm_append_right_iff _).mp (hpw.trans
        ((List.Perm.of_eq (Value.arlLift_folds_m140D α' τ_p' τ_c' β' X _ L)).append_left _))
    have hvs : (Values.folds (vs.set k f')).Perm (Values.folds vs) := by
      simpa using Values.folds_set_perm (R := []) (N := []) (by simpa using hf)
        (List.getElem?_eq_getElem hkk)
    exact hvs.cons _
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := by
    have hsw := Env.folds_swap_perm hl hrK hwK
    exact Env.hctx_eq_of_folds_perm ((List.perm_append_left_iff _).mp
      (hsw.trans (hfolds.append_right _)))
  have hpc := hk.pmbAnchorsHidden.envRead hr
  have hAD : ∀ {Γa : BC.LftCtx}, N.AnchorsDead Γa →
      (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)).AnchorsDead Γa :=
    fun hd => (Value.shrWrap_anchorsDead_m121D _ _ L).mpr hd
  have hf := hpc.read (Read.adtField_pwc hkk)
  refine ⟨hk.pmbAnchorsHidden.envWrite hw hr (by rw [hK])
      (Value.PmbAnchorsHiddenG.raiseField hkk hpc
        (hf.write hwP hrN (Value.arlLift_pmb_m140D α' τ_p' τ_c' β' X (hf.read hrN) L)
          fun _ hd => hAD hd))
      (fun _ hd => ⟨hd.1, hd.2.set (hwP.anchorsDead_of_read hrN hAD (hd.2.get _ hkk))⟩),
    Env.PhiFoldExists.envWrite_reads hk.phiFoldExists hw fun hq => ?_⟩
  have hφK : Value.PhiFoldExistsV (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) :=
    fun Q' _ _ _ _ _ _ _ _ hq' => hk.phiFoldExists (π := ⟨i, Q ++ Q'⟩) (.base hl (hrK.append hq'))
  have hφf := hφK.read (Read.adtField_pwc hkk)
  exact Value.PhiFoldExistsV.raiseField hkk hφK
    (hφf.write hwP (Value.arlLift_phi_m140D α' τ_p' τ_c' β' X (hφf.read hrN) L)) _ _ _ _ _ _ _ _ _
    hq

/-- **The rest of the End-exit kit is kept by the walk** (`Env.WalkStable`): the anchor's raise
    keeps the folds (`Value.RaiseWrap.folds_perm`, so `Γ^Ω`), the pinned contents' dead anchors
    (`Value.RaiseWrap.pmbAnchorsHidden`, `Value.RaiseWrap.anchorsDead` for a write below a pinned
    borrow) and `phi_fold_exists` (`Value.RaiseWrap.phiFoldExists`). Round 41: every kind at once,
    replacing the chain residue. -/
theorem Env.ExitKitRest.walkStable (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env.WalkStable D Δ Γ (Env.ExitKitRest D Δ Γ) := by
  intro Tr Ω Ω' hs hk
  rcases hs with hs | ⟨i, hfd, -⟩ | hs | hs | hs | hs | hs
  rotate_left
  · exact hfd.kitRest_m16w3 hk
  · exact hs.kitRest hk
  · /- round m332A: an AW step writes a dead borrow retaining the node (round m458B: any leaf) -/
    obtain ⟨-, π, n, d, hr, hw, hdw, -⟩ := hs
    exact hk.actLeafWrite_m458B hdw hr hw
  · /- round m391A: a RAISE-DR step, as a chain -/
    exact hs.kitRest hk
  · /- round m605B: an FF-NORM step -/
    exact hs.kitRest hk
  · /- round m620A: an RC-W step (its conjunct) -/
    exact hs.kitRest hk
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK,
    hrw, -, -, -, -, -, -, -, hwK, rfl, -⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hw : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := by
    have hsw := Env.folds_swap_perm hl hrK hwK
    exact Env.hctx_eq_of_folds_perm ((List.perm_append_left_iff _).mp
      (hsw.trans (hrw.folds_perm.append_right _)))
  have hpc := hk.pmbAnchorsHidden.envRead hr
  refine ⟨hk.pmbAnchorsHidden.envWrite hw hr (by rw [hK]) (hrw.pmbAnchorsHidden hpc)
      (fun _ => hrw.anchorsDead),
    Env.PhiFoldExists.envWrite_reads hk.phiFoldExists hw fun hq => ?_⟩
  have hφK : Value.PhiFoldExistsV (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) :=
    fun Q' _ _ _ _ _ _ _ _ hq' => hk.phiFoldExists (π := ⟨i, Q ++ Q'⟩) (.base hl (hrK.append hq'))
  exact hrw.phiFoldExists hφK _ _ _ _ _ _ _ _ _ hq

end BorrowCheck.LLBCA

end

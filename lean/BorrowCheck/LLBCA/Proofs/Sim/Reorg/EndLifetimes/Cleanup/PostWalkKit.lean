module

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
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.EscWrap404
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkDesc404
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DeadGood403
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbXF431
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbC5431
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbStuck434
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.EscSite438
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkDescX469
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.OutDRNS465
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinRun447
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigCov466
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigCovKit471

/-!
# The post-phase walk with leaves and chains: progress and kit (designs R27.36 §2.6, R27.37 §3)

`Env.postWalk_progress_m7w3` (round m7; its open cases `Env.ProgressOpen`, the former
`Env.postWalk_progress_TODO`) restates `Env.postWrapWalk_progress_TODO` (FALSE as stated: crates
CNM, CNMD, CNMW, CNME of `reports/bc3-inv-wrapraise.md` need a raise of inner headers, crate
InvPGWLB of `reports/bc3-inv-pgw.md` a wrap through a type-level loan layer, crate AtkPGWP1 of
`reports/bc3-atk-pgw.md` a VML leaf) over the walk `Env.PostWalkStep`, with the landing trigger
`Env.LandingTrigger` (R27.37 §3): a live mutable borrow below an outer landing slot of the phase,
on a folded spine, outside activated content, below no forgettability source.

`Env.postPhaseWalk_walk` builds the walk (termination on `Env.openMbCount`), `Env.postPhaseWalk_kit`
packages it for `Call/Framing/Refinement/MetadataChoice.lean`. Round 40: the old pipeline
(`Env.postPhaseWrap_kit`, `Env.postWrapWalk_progress_TODO`, `Env.PostWrapStep`) is deleted.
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

/-- **A raise decreases the lexicographic measure** `(openMbCount, rlFreeCount)` (F6″ §9.3.5,
    round 47): a wrapping leaf over an open mutable borrow decreases the first component
    (`Value.RaiseWrap.openMbCount_lt`), a de-reservation or an ARL wrap (of a holder of a live
    reservation, `leafArl`'s premise) the second, keeping the first. -/
theorem Value.RaiseWrap.lex_lt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' c : Value} {P : PathElems} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) (hm : lf.IsWrap → c.HasOpenMb) :
    Prod.Lex (· < ·) (· < ·) (K'.openMbCount, K'.rlFreeCount) (K.openMbCount, K.rlFreeCount) := by
  by_cases hw : lf.IsWrap
  · exact .left _ _ (h.openMbCount_lt (hm hw) hw)
  · have hra : lf.IsRes ∨ lf.IsArl := by
      cases lf with
      | bot => exact absurd trivial hw
      | vml => exact absurd trivial hw
      | res => exact .inl trivial
      | arl => exact .inr trivial
    obtain ⟨he, hl⟩ := h.counts.2 hra
    rw [he]
    exact .right _ hl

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

theorem Values.walkNodes_set_m10w3 :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.walkNodes (vs.set i x) + y.walkNodes = Values.walkNodes vs + x.walkNodes
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.walkNodes]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.walkNodes_set_m10w3 (x := x) h
      simp only [List.set_cons_succ, Values.walkNodes]
      omega

/-- **A write off a `⊥` and a VML replaces the walk nodes of the old node by those of the new
    one** (the `Value.walkNodes` twin of `Write.openMbCount_add`). -/
theorem Write.walkNodes_add_m10w3 {w w' nv old : Value} {P : PathElems} (hw : Write w P nv w')
    (hr : Read w P old) (hb : PathElem.bot ∉ P) (hnv : w.NoVmlAlong P) :
    w'.walkNodes + old.walkNodes = w.walkNodes + nv.walkNodes := by
  induction hw generalizing old with
  | base hP hout =>
      subst hP hout
      have h := hr.det (.base rfl rfl)
      subst h
      omega
  | bot hv hP _ _ _ | deadMutBorrow hv hP _ _ _ | deadShrBorrow hv hP _ _ _ =>
      subst hP; simp at hb
  | virtualMutLoan hv hP hout _ _ =>
      subst hv hP
      exact hnv.not_vml.elim
  | var hv hP hout _ ih | derefBox hv hP hout _ ih
  | pinnedMutBorrow hv hP hout _ ih | cyclicMutBorrow hv hP hout _ ih
  | fakeMutLoan hv hP hout _ ih
  | shrLoan hv hP hout _ ih
  | activatedResBorrow hv hP hout _ ih | resLoan hv hP hout _ ih
  | activatedResLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih
  | ifThenElse hv hP hout _ ih | derefMutBorrow hv hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child rfl) (by simpa using hb) (hnv.tail rfl)
      simp only [Value.walkNodes]
      omega
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hlookup hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child hlookup) (by simpa using hb) (hnv.tail hlookup)
      have hs := Values.walkNodes_set_m10w3 (x := v_i') hlookup
      simp only [Value.walkNodes]
      omega
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hlookup hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child hlookup) (by simpa using hb) (hnv.tail hlookup)
      have hs := Values.walkNodes_set_m10w3 (x := υ') hlookup
      simp only [Value.walkNodes]
      omega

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

private theorem sum_map_set_wn {f : BC.Binder × Value → Nat} :
    ∀ {l : List (BC.Binder × Value)} {i : Nat} {x y : BC.Binder × Value}, l[i]? = some y →
      ((l.set i x).map f).sum + f y = (l.map f).sum + f x
  | [], _, _, _, h => by simp at h
  | a :: l, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | a :: l, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := sum_map_set_wn (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- `Env.walkNodes` across an update of a binding. -/
theorem Env.walkNodes_update_m10w3 {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) :
    (Ω.update i out).walkNodes + root.walkNodes = Ω.walkNodes + out.walkNodes := by
  have hs : ((Ω.bindings.set i (b, out)).map fun q => q.2.walkNodes).sum + root.walkNodes =
      (Ω.bindings.map fun q => q.2.walkNodes).sum + out.walkNodes :=
    sum_map_set_wn (f := fun q : BC.Binder × Value => q.2.walkNodes) hget
  unfold Env.walkNodes
  rw [Env.bindings_update Ω i out hget]
  exact hs

/-- **A walk write decreasing the anchor's triple decreases the environment's** (the twin of
    `Env.walkWrite_lex_lt` for `Env.WalkLex`). -/
theorem Env.walkWrite_walkLex_m10w3 {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {hd hd' : Option AdtHeader} {τs τs' : List BC.Ty}
    {vs vs' : List Value} {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false hd τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false hd' τs' vs' ηs' ζ' φ') out)
    (hlt : Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
      ((Value.adt T n false hd' τs' vs' ηs' ζ' φ').openMbCount,
        (Value.adt T n false hd' τs' vs' ηs' ζ' φ').rlFreeCount,
        (Value.adt T n false hd' τs' vs' ηs' ζ' φ').walkNodes)
      ((Value.adt T n false hd τs vs ηs ζ φ).openMbCount,
        (Value.adt T n false hd τs vs ηs ζ φ).rlFreeCount,
        (Value.adt T n false hd τs vs ηs ζ φ).walkNodes)) :
    Env.WalkLex (Ω.update i out) Ω := by
  have hb := (Value.FoldedSpineAlong.var_bot_not_mem hQ).2
  have h1 := hwK.openMbCount_add hrK hb hQ.noVml
  have h2 := hwK.rlFreeCount_add (.inl fun old hr => by
    obtain rfl := Read.det hr hrK
    rfl) hrK
  have h3 := Env.rlFreeCount_update (out := out) hget
  have h4 := hwK.walkNodes_add_m10w3 hrK hb hQ.noVml
  have h5 := Env.walkNodes_update_m10w3 (out := out) hget
  unfold Env.WalkLex
  rcases Prod.lex_def.mp hlt with hlt | ⟨he, hlt⟩
  · exact .left _ _ (Env.openMbCount_update_lt hget (by omega))
  · rw [Env.openMbCount_update_eq hget (by simp only at he; omega)]
    refine .right _ ?_
    rcases Prod.lex_def.mp hlt with hlt | ⟨he', hlt⟩
    · exact .left _ _ (by simp only at hlt; omega)
    · have : (Ω.update i out).rlFreeCount = Ω.rlFreeCount := by simp only at he'; omega
      rw [this]
      exact .right _ (by simp only at hlt; omega)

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

/-- **The deactivation of a live reservation in a walk anchor's field** (round m11, w3; the port
    of `Env.FoldResFlipStep.of_activationRebuild`'s leaf to any frame): from the activation
    guard at `∅` (`hs`, `hf`, with `hwm`, `hcl` the guard type's well-formedness),
    `Subtype.resLoan_flip_of_activation_frf` with the content's forgettability moved from BC
    (`Forgettable.of_toBC`: the content well formed, valid, hidden-live and with dead anchors by
    the walk's invariant), the stored futures and visibility from the reservation's
    well-formedness. -/
theorem Env.SimInvariantCore.deresSubtype_m11w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hs : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e)) :
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l)) ∧
    (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hc.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hrC : Read root ((Q ++ .field k :: P) ++ [.loan]) v_c :=
    hrAll.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  have hal : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  obtain ⟨-, -, -, -, halc, -, -, -⟩ := hal
  have hHLc : v_c.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrC).hidden_subset η hη))
  have hbot : PathElem.bot ∉ (Q ++ .field k :: P) ++ [.loan] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or, List.mem_nil_iff,
      or_false]
    exact ⟨hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine P hP).var_bot_not_mem.2⟩
  have hancC : v_c.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrC hbot
  unfold Value.WellFormed at hnwf
  obtain ⟨-, h₂, h₃, hvc, hct, hcpf, hseq, -, hvis, hwp, hwff, hws⟩ := hnwf
  have hfc : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ true v_c.toBC →
      Forgettable D Δ (Env.hctx Γ Ω) ∅ true v_c :=
    fun hb' => (Forgettable.of_toBC hD hvc halc rfl hb'.change_alpha_inside hHLc
      hancC).change_alpha_inside
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hD hwm hcl hf
  have hep' : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ e τ_p := hep
  refine ⟨fun _ => Subtype.resLoan_flip_of_activation_frf hD hs hwm hcl hf hfc hseq hvis, ?_⟩
  unfold Value.WellFormed
  exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h₂, h₃, hvc, hct, hcpf, hseq,
    fun _ => ⟨(.emptyDead rfl), hs.trans hep', hfc (.subtype hs hfe.change_alpha_inside)⟩, hvis,
    hwp, hwff, hws⟩

/-- **A node at a loan-spine path of a walk anchor's field is forgettable at `inside = true` as
    soon as its BC view is** (round m11, w3; `Forgettable.of_toBC` with the node's
    well-formedness, validity, hidden-liveness and dead anchors from the walk's invariant, the
    index moved by `change_alpha_inside`). -/
theorem Env.SimInvariantCore.forgettableAt_m11w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {N : Value} {Α : BC.LftSet}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α true N.toBC) :
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) true N := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hc.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hal : N.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHL : N.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrAll).hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine P hP).var_bot_not_mem.2⟩
  have hanc : N.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  exact Forgettable.of_toBC hD hnwf hal rfl hf.change_alpha_inside hHL hanc

/-- **The self-typed VML at a node of a fold field** (round m404B, RF-DESC): the view of the node is
    valid, and `VML(ρ, ρ, N, toBC N, [])` is well formed at the node's index given its LLBCα
    forgettability inside. -/
theorem Env.SimInvariantCore.vmlSelf_m404B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {N : Value} (ρ : Lifetime)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N)
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) true N) :
    N.toBC.ValidLifetimes (Env.hctx Γ Ω) ∧
      (Value.virtualMutLoan ρ ρ N N.toBC []).WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hal : N.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hNwf : N.toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
  refine ⟨toBC_allLive (hnwf.weak hD) hal rfl, ?_⟩
  unfold Value.WellFormed
  exact ⟨hnwf, .reflOld rfl, .reflOld rfl, trivial, hforg.change_alpha_inside, hNwf,
    fun _ h => by cases h⟩

/-- **The rewritten anchor is well formed** (round m12, w3; the well-formedness half of
    `Env.foldFieldRewrite_reorg`, at any frame): replacing the node `N` at a loan-spine path `P`
    of the field `k` by `u`, with `N ≤ u` at `N`'s index (`hleaf`), `u` well formed there
    (`hxwf`) and the new field re-checked against the field type (`hre`), keeps the folded value
    well formed. -/
theorem Env.SimInvariantCore.foldWfAfter_m12w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {N u f' : Value}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N) (hwP : Write vs[k] P u f')
    (hleaf : ∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ N u)
    (hxwf : u.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h => by cases h) hwff hrN hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => hleaf Λ''
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hxwf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    fun T_d hT hk' => ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) (hfield T_d hT hk').1,
      hre T_d hT hk'⟩
  exact (Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty hwff' hsubf).1

/-- **The ARL wrap of a live reservation realizing an activation site** (round m13, w3): the
    reservation `RL(true, …, α, τ_p, v_c, …, β, τ_f, τs_l)` at a loan-spine path of a walk
    anchor's field is below `ARL(∅, τ_p, e, β, L, RL(true, …))`, `L` its latest future and
    `&∅ mut(τ_p | e)` the activation guard, at every loan set (Subtype-ActivatedReservedLoan-Right,
    `∅` dead), and that node is well formed at the reservation's index. The leaf
    `toBC RL(true) ≤ mut_loan β L` is BC's Trans of Subtype-ReservedLoan (to the region `∅`, the
    content `toBC v_c ≤ e` at `filterLe(α, Α)`, `hcont`) and Subtype-ReservedLoan-Activate
    (`Compat e L`, the guard's forgettability `hfv`). Round m14: the ARL's parameters are the
    guard's `(τ_p, e)` (were `(L, L)`, whose view's re-check needs `L` forgettable inside a borrow,
    FALSE in general): its view `res_loan(∅, τ_p, e, β, L)` re-checks wherever `mut_loan β L`
    does (`arl_recheckH_m14w3`); `e`'s well-formedness and `Compat τ_p e` come from the guard's
    (`guard_facts_m14w3`) or from the field's derivation (`arlRoute_m14w3`). -/
theorem Env.SimInvariantCore.arlLeaf_m13w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hcont : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (BC.LftSet.filterLe (Env.hctx Γ Ω) α
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
      v_c.toBC e)
    (hfv : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hcomp : BC.Compat D e (latestFuture τ_f τs_l)) (hpe : BC.Compat D τ_p e)
    (hwe : e.WellFormed D Δ.toBC) :
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (.activatedResLoan none τ_p e β
        (latestFuture τ_f τs_l) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))) ∧
    (Value.activatedResLoan none τ_p e β
        (latestFuture τ_f τs_l) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)).WellFormed
      D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    τ_p.WellFormed D Δ.toBC := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have h₁ : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC
      (.resLoan none τ_p e β (latestFuture τ_f τs_l)) :=
    .resLoan (by simp [Value.toBC]) rfl (BC.LftLe.deadLe (.emptyDead rfl)) .refl .refl hcont .refl
  have h₂ : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)
      (.resLoan none τ_p e β (latestFuture τ_f τs_l)) (.mutLoan β (latestFuture τ_f τs_l)) :=
    .resLoanActivate rfl rfl (by decide) (.emptyDead rfl) hcomp hfv
  have hN' := h₁.trans h₂
  have hnwf' := hnwf
  unfold Value.WellFormed at hnwf'
  obtain ⟨-, -, -, -, -, -, -, -, -, hwp, hwf', hws⟩ := hnwf'
  have hwL : BC.Ty.WellFormed D Δ.toBC (latestFuture τ_f τs_l) := by
    rcases List.mem_cons.mp (latestFuture_mem τ_f τs_l) with he | hm
    · rw [he]
      exact hwf'
    · exact hws _ hm
  refine ⟨fun _ => .activatedResLoanRight rfl (.emptyDead rfl) hpe hcomp hN', ?_, hwp⟩
  unfold Value.WellFormed
  exact ⟨.emptyDead rfl, .resLoan rfl hpe (hpe.trans hcomp) hwp hwe hwL, hnwf, hN'⟩

/-- **The ARL realization's leaf data from the field's own derivation** (round m14, w3; the
    index matching): on the route `Value.ArlRoute_m14w3` (no fold anchor, a structural site
    path), Subtype-ReservedLoan-Left's premises at the BC index along the path move to the
    reservation's LLBCα index (`Value.alphaS_retarget`: the BC view filters at a borrow's current
    view, LLBCα at its initial lifetime, which is above it), and give the guard's facts. -/
theorem Env.SimInvariantCore.arlRoute_m14w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hS : vs[k].StructAlong P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hd : ResLeftData_m14w3 D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P)) α τ_p v_c.toBC (latestFuture τ_f τs_l) e) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (BC.LftSet.filterLe (Env.hctx Γ Ω) α
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
      v_c.toBC e ∧
    BC.Compat D e (latestFuture τ_f τs_l) ∧ BC.Compat D τ_p e ∧ e.WellFormed D Δ.toBC := by
  obtain ⟨hs, hpc, hcf, hce, -⟩ := hd
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hret := Value.alphaS_retarget P hwff hS (Α' := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
    (fun β hβ => .inr ⟨β, hβ, BC.LftLe.refl⟩)
  have hnwf := Value.WellFormed.read_at_spine hrN hwff
    (Value.LoanSpineAlong.foldedSpine P (Value.StructAlong.loanSpine (act := false) P hS))
  unfold Value.WellFormed at hnwf
  obtain ⟨-, -, -, hvc, -⟩ := hnwf
  have hτc : v_c.toBC.WellFormed D Δ.toBC := (hvc.weak hD).toBCWF
  have hwe : e.WellFormed D Δ.toBC :=
    ((hs.wellFormedL_iff hD hτc.closed).mp hτc.toL).toWF ((hs.closed_iff hD).mp hτc.closed)
  exact ⟨hs.retarget_alpha (BC.AlphaRetarget.filterLe hret), hce.symm.trans hcf,
    hpc.trans hce, hwe⟩

/-- **The reservation's validity at a walk anchor's field** (round m14, w3): `τ_p`, the latest
    future `L` and `β` are valid (`Value.AllValidLifetimes` of the reservation). -/
theorem Env.SimInvariantCore.resValid_m14w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hb : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) :
    τ_p.ValidLifetimes (Env.hctx Γ Ω) ∧ (latestFuture τ_f τs_l).ValidLifetimes (Env.hctx Γ Ω) ∧
      BC.LftValid (Env.hctx Γ Ω) β := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  have hrAll : Read root (Q ++ .field k :: P) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hal := (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  simp only [Value.AllValidLifetimes] at hal
  obtain ⟨-, -, -, hβ, -, hvp, hvf, hvs⟩ := hal
  refine ⟨hvp, ?_, hβ⟩
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs_l) with he | hm
  · rw [he]
    exact hvf
  · exact hvs _ hm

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

/-- **The VML realization's facts on the derivation route** (round m16, w3; w1's
    `Env.FoldWrapVStepM.of_killTyped` at any frame): in a field of an unanchored fold
    (`ζ = none`), along a structural path `P` where the field type reads `mut_loan ρ τ_N` (`hτ`)
    and `N`'s killed typing `toBC N ≤ τ_N` in `kill ρ` holds at the BC index (`hkf`), the VML
    `VML(ρ, ρ, N, τ_N, [])`: its killed typing at `N`'s LLBCα index (`Value.alphaS_retarget`),
    `τ_N`'s validity (the field type's), its well-formedness, and the re-check of the rewritten
    field (`BC.SubtypeTF.structPath_inv`'s rebuild with the reflexive leaf: the VML's view is the
    field type's node; a Dead-Right crossing is excluded by `hnDR`, the walk's DEAD-RIGHT-F
    dispatch). -/
theorem Env.SimInvariantCore.vmlRoute_m16w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {N f' : Value} {ρ : Lifetime} {τ_N : BC.Ty}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hS : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hτ : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N))
    (hkf : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) (BC.Ty.alphaS (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC (PathElems.toBCS P)) N.toBC τ_N)
    (hnDR : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) true N)
    (hwP : Write vs[k] P (.virtualMutLoan ρ ρ N τ_N []) f') :
    BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ))
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) N.toBC τ_N ∧
    τ_N.ValidLifetimes (Env.hctx Γ Ω) ∧
    (Value.virtualMutLoan ρ ρ N τ_N []).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt none)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        ∃ τ', Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P
          (.mutLoan (some (.free ρ)) τ') := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨T_d, hT, -, -, hτs, -, -, -, hlen, -, hty, hvs, hτwf⟩ := hwfK₀
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  have hsubBC : BC.Subtype D Δ.toBC Γh ΑK vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk'
  have hτk := hτ T_d hT hk'
  have hτkwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hτNwf : τ_N.WellFormed D Δ.toBC :=
    (BC.Ty.WellFormed.mutLoan_iff.mp (hτk.wellFormed hτkwf)).1
  -- the killed typing, at `N`'s LLBCα index
  have hret := Value.alphaS_retarget (Γ := Γh) (Α' := ΑK) (f := vs[k]) P hwfk hS
    (fun β hβ => .inr ⟨β, hβ, .reflOld rfl⟩)
  have hkill : BC.Subtype D Δ.toBC (Γh.killOpt (some ρ)) (Value.alphaAt Γh ΑK vs[k] P) N.toBC
      τ_N :=
    hkf.retarget_alpha fun b hb => (hret b hb).elim
      (fun hd => .inl ((BC.Ctx.Le.kill_self _ _).lftDead hd))
      (fun ⟨g, hg, hbg⟩ => .inr ⟨g, hg, (BC.Ctx.Le.kill_self _ _).lftLe hbg⟩)
  -- the node's well-formedness
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine P hS⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  -- the stored type's validity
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
  have hτNal : τ_N.ValidLifetimes Γh :=
    (BC.Ty.ValidLifetimes_mutLoan.mp (hτk.allValid_wvs hτf)).2
  have hbwf : (Value.virtualMutLoan ρ ρ N τ_N []).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P) := by
    unfold Value.WellFormed
    exact ⟨hnwf, .reflOld rfl, hkill, trivial, hforg.change_alpha_inside, hτNwf,
      fun _ h => by cases h⟩
  refine ⟨hkill, hτNal, hbwf, fun T_d' hT' hk'' => ?_, fun T_d' hT' hk'' => ?_⟩
  swap
  · cases hT.unique hT'
    exact ⟨τ_N, Value.structAtD_of_tf_m17w3 hD P hS hfwf (hsubBC.toTransFree hD hfwf) hτk
      (hnDR T_d hT hk'')⟩
  cases hT.unique hT'
  have hσP := Read.structAt_toBC hrN hS
  rcases BC.SubtypeTF.structPath_inv hσP hfwf (hsubBC.toTransFree hD hfwf) with
    ⟨τu, hstu, -, hrepc⟩ | ⟨Q₁, e, Q₂, τ₂, hQe, hst₁, hnh⟩ | hdr
  · cases hstu.det hτk
    have hrep := Write.toBC_replaceAt_struct P hS hrN hwP
    have hleaf' : BC.SubtypeTF D Δ.toBC Γh (BC.Ty.alphaS Γh ΑK vs[k].toBC (PathElems.toBCS P))
        (Value.virtualMutLoan ρ ρ N τ_N []).toBC (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N) :=
      .refl (by simp [Value.toBC, latestFuture])
    exact (hrepc _ _ hrep hleaf').toSubtype
  · rw [hQe] at hτk
    exact absurd (hτk.prefix_structHead hst₁) hnh
  · exact absurd hdr (hnDR T_d hT hk'')

/-- **A de-reservation in a field of an anchor is a walk write** (round m9, w3; the step-local
    half of `Env.ProgressOpen.realizeActDeres`): the leaf `RL(true) ↦ RL(false)` at a loan-spine
    path of the field `k` of the folded value at `Q` is `Value.RaiseWrap.leafRes` with the
    anchor's own type arguments (reflexive header subtyping), hence an `Env.PostWalkStepW`, and
    it lowers `Env.WalkLex` (`Value.RaiseWrap.lex_lt`: the second component). -/
theorem Env.PostWalkStepW.of_deres_m9w3 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {f' : Value} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value} {vis : Bool} {τs_l : List BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hvl : ∀ τ ∈ τs, τ.ValidLifetimes (Env.hctx Γ Ω))
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hwP : Write vs[k] P (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) f')
    (hsub : ∀ Λ, vs[k].loanSet ⊆ Λ → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P))
    (hspine : Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.field k :: P))
    (hunb : Env.CrossedUnburied D Ω i root (Q ++ .field k :: P))
    (hlu : Env.WalkPathUnburied_m298B D Ω i root (Q ++ .field k :: P) True)
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out) :
    Env.PostWalkStepW D Δ Γ Tr Ω (Ω.update i out) ∧ Env.WalkLex (Ω.update i out) Ω := by
  have hrw : Value.RaiseWrap D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (.res ℓ α₀ τ_p v_c vis β₀ β τ_f τs_l) :=
    .leafRes hk .refl (fun _ _ _ => .refl) hvl hwfK hP hrc hwP hsub hwfK'
  refine ⟨⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs.set k f', ηs, ζ, φ, .field k :: P, _, _,
    hget, hQ, hrK, hrw, hcr, trivial, Env.WalkLeafEncl_m286C.of_not_vml (fun _ _ h => by cases h),
    (hspine.toL_m30w3 _), hunb, (Env.WalkPathUnburied_m298B.of_true_m298B hlu),
    Env.WalkNamed_m312A.of_direct_not_vml_m312A hk hrK hwP hwK (fun _ _ h => by cases h), hwK,
    rfl, hcur⟩, ?_⟩
  exact Env.WalkLex.of_pair_m7w3
    (Env.walkWrite_lex_lt hget hQ hrK hwK (hrw.lex_lt fun h => h.elim))

/-- **A VML leaf in a field of an anchor is a walk write** (round m10, w3; the step-local half
    of `Env.ProgressOpen.realizeRF`): `N` at a loan-spine path of the field `k` of the fold at
    `Q` becomes `VML(ρ, ρ, N, toBC N, [])` (`Value.RaiseWrap.leafVml` with the anchor's own type
    arguments), an `Env.PostWalkStepW`; it lowers `Env.WalkLex` — the open mutable borrows when
    `N` has one, otherwise, both counts kept, the walk nodes (`hN`: `N` not itself a ⊥ or a VML,
    `reports/bc3-w3-m7.md` §1.3). Round m289A (`reports/bc3-wC-m286.md` cp. 3): one more
    hypothesis `hencl`, the step's conjunct `Env.WalkLeafEncl_m286C` (a hidden `ρ` at an outer
    anchor: the leaf lies inside a fold hiding `ρ`'s chain). -/
theorem Env.PostWalkStepW.of_vml_m10w3 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {N f' : Value} {ρ : Lifetime} {τ_N : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hvl : ∀ τ ∈ τs, τ.ValidLifetimes (Env.hctx Γ Ω))
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N)
    (hwP : Write vs[k] P (.virtualMutLoan ρ ρ N τ_N []) f')
    (hst : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        ∃ τ', Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P
          (.mutLoan (some (.free ρ)) τ'))
    (hlive : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) true N)
    (hkt : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ))
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) N.toBC τ_N)
    (hvτ : τ_N.ValidLifetimes (Env.hctx Γ Ω))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P))
    (hleaf : Ω.curFrame.bindings.length ≤ i → ρ ∈ Γ.frozen ∨ ρ ∈ Ω.hidden)
    (hencl : Ω.curFrame.bindings.length ≤ i → ρ ∈ Ω.hidden →
      root.InsideFoldedHidingChainAlong Ω (Q ++ .field k :: P) ρ)
    (hspine : Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.field k :: P))
    (hunb : Env.CrossedUnburied D Ω i root (Q ++ .field k :: P))
    (hlu : Env.WalkPathUnburied_m298B D Ω i root (Q ++ .field k :: P) True)
    (hvn : Ω.curFrame.bindings.length ≤ i → ρ ∈ Ω.hidden ∨
      ∃ (L₁ S : PathElems) (v : Value), Q ++ .field k :: P = L₁ ++ S ∧ S ≠ [] ∧
        Read root L₁ v ∧ v.SpineNames_m312A ρ)
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hN : 0 < N.walkNodes) :
    Env.PostWalkStepW D Δ Γ Tr Ω (Ω.update i out) ∧ Env.WalkLex (Ω.update i out) Ω := by
  have hrw : Value.RaiseWrap D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P) N (.vml ρ τ_N) :=
    .leafVml hk .refl (fun _ _ _ => .refl) hvl hwfK hP hrN hwP hst hlive hforg hkt hvτ hwfK'
  refine ⟨⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs.set k f', ηs, ζ, φ, .field k :: P, _, _,
    hget, hQ, hrK, hrw, hcr, hleaf, fun hi ρ' τ' he hh => by
      cases he
      exact hencl hi hh, (hspine.toL_m30w3 _), hunb, (Env.WalkPathUnburied_m298B.of_true_m298B hlu),
    Env.WalkNamed_m312A.of_direct_m312A hk hrK hwP hwK (fun hi ρ' τ' he => by
      cases he
      exact hvn hi), hwK, rfl, hcur⟩, ?_⟩
  refine Env.walkWrite_walkLex_m10w3 hget hQ hrK hwK ?_
  obtain ⟨hb, hnv⟩ := hP.botVml
  have h1 := hwP.openMbCount_add hrN hb hnv
  have h2 := hwP.rlFreeCount_add (.inr hP) hrN
  have h3 := hwP.walkNodes_add_m10w3 hrN hb hnv
  have s1 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
  have s2 := Values.rlFreeCount_set (x := f') (List.getElem?_eq_getElem hk)
  have s3 := Values.walkNodes_set_m10w3 (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.openMbCount, Value.rlFreeCount, Value.walkNodes] at h1 h2 h3 ⊢
  by_cases h0 : N.openMbCount = 0
  · rw [show Values.openMbCount (vs.set k f') = Values.openMbCount vs by omega]
    refine .right _ ?_
    rw [show Values.rlFreeCount (vs.set k f') = Values.rlFreeCount vs by omega]
    exact .right _ (by omega)
  · exact .left _ _ (by omega)

/-- **An ARL wrap in a field of an anchor is a walk write** (round m10, w3; the step-local half
    of `Env.ProgressOpen.realizeActArl`): `N`, holding a live reservation, at a loan-spine path
    of the field `k` of the fold at `Q` becomes `ARL(α', τ_p', τ_c', β', X, N)`
    (`Value.RaiseWrap.leafArl` with the anchor's own type arguments), an `Env.PostWalkStepW`; it
    lowers `Env.WalkLex` (`Value.RaiseWrap.lex_lt`: the second component). -/
theorem Env.PostWalkStepW.of_arl_m10w3 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {N f' : Value} {α' β' : Option Lifetime}
    {τ_p' τ_c' X : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hvl : ∀ τ ∈ τs, τ.ValidLifetimes (Env.hctx Γ Ω))
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N)
    (hwP : Write vs[k] P (.activatedResLoan α' τ_p' τ_c' β' X N) f')
    (hsub : ∀ Λ, vs[k].loanSet ⊆ Λ → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ N
      (.activatedResLoan α' τ_p' τ_c' β' X N))
    (hlv : BC.LftValid (Env.hctx Γ Ω) α' ∧ BC.LftValid (Env.hctx Γ Ω) β' ∧
      τ_p'.ValidLifetimes (Env.hctx Γ Ω) ∧ τ_c'.ValidLifetimes (Env.hctx Γ Ω) ∧
      X.ValidLifetimes (Env.hctx Γ Ω))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hN : N.HoldsLiveResW)
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P))
    (hspine : Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.field k :: P))
    (hunb : Env.CrossedUnburied D Ω i root (Q ++ .field k :: P))
    (hlu : Env.WalkPathUnburied_m298B D Ω i root (Q ++ .field k :: P) True)
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out) :
    Env.PostWalkStepW D Δ Γ Tr Ω (Ω.update i out) ∧ Env.WalkLex (Ω.update i out) Ω := by
  have hrw : Value.RaiseWrap D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P) N
      (.arl α' τ_p' τ_c' β' X) :=
    .leafArl hk .refl (fun _ _ _ => .refl) hvl hwfK hP hrN hwP hsub hlv hwfK' hN
  refine ⟨⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs.set k f', ηs, ζ, φ, .field k :: P, _, _,
    hget, hQ, hrK, hrw, hcr, trivial, Env.WalkLeafEncl_m286C.of_not_vml (fun _ _ h => by cases h),
    (hspine.toL_m30w3 _), hunb, (Env.WalkPathUnburied_m298B.of_true_m298B hlu),
    Env.WalkNamed_m312A.of_direct_not_vml_m312A hk hrK hwP hwK (fun _ _ h => by cases h), hwK,
    rfl, hcur⟩, ?_⟩
  exact Env.WalkLex.of_pair_m7w3
    (Env.walkWrite_lex_lt hget hQ hrK hwK (hrw.lex_lt fun h => h.elim))

/-- **A `⊥` leaf in a field of an anchor is a walk write** (round m318I, `reports/bc3-wI-m318.md` cp. 3; ported in round m320B): `c` at a loan-spine path
    `P` of the field `k` of the fold at `Q` becomes `⊥(c)` — `Value.RaiseWrap.leafBot` with the
    anchor's own type arguments — an `Env.PostWalkStepW`; it lowers `Env.WalkLex` (the open
    mutable borrows when `c` has one, else (the free reservations kept: `⊥(c)` counts `c`'s) the
    walk nodes: `hN`, `c` is not itself a `⊥` or a VML). The endpoint of the leaf path is not asked to be
    unburied (`hlu` at `E := False`), nor the endpoint's hard lifetimes (`hspineS`, strict part). -/
theorem Env.PostWalkStepW.of_bot_m318I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {c f' : Value} {τ_b A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hvl : ∀ τ ∈ τs, τ.ValidLifetimes (Env.hctx Γ Ω))
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].LoanSpineAlong false P) (hrc : Read vs[k] P c)
    (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hst : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P (.bot A) ∧
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    (hA : BC.Compat D A (.bot τ_b))
    (hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) false c)
    (hct : CompatType D c τ_b) (hτb : BC.Ty.WellFormed D Δ.toBC τ_b)
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P))
    (hspineS : Env.WalkSpineOkS_m30w3 Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.field k :: P))
    (hunb : Env.CrossedUnburied D Ω i root (Q ++ .field k :: P))
    (hlu : Env.WalkPathUnburied_m298B D Ω i root (Q ++ .field k :: P) False)
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hN : 0 < c.walkNodes) :
    Env.PostWalkStepW D Δ Γ Tr Ω (Ω.update i out) ∧ Env.WalkLex (Ω.update i out) Ω := by
  have hrw : Value.RaiseWrap D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P) c (.bot τ_b) :=
    .leafBot hk .refl (fun _ _ _ => .refl) hvl hwfK hP hrc hwP hst hA hcwf hforg hct hτb hwfK'
  refine ⟨⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs.set k f', ηs, ζ, φ, .field k :: P, _, _,
    hget, hQ, hrK, hrw, hcr, trivial, Env.WalkLeafEncl_m286C.of_not_vml (fun _ _ h => by cases h),
    ⟨hspineS, fun h => absurd rfl (h τ_b)⟩, hunb,
    fun hi L₁ S hL hE => hlu hi L₁ S hL (hE.imp id fun h => h τ_b rfl),
    Env.WalkNamed_m312A.of_direct_not_vml_m312A hk hrK hwP hwK (fun _ _ h => by cases h), hwK,
    rfl, hcur⟩, ?_⟩
  refine Env.walkWrite_walkLex_m10w3 hget hQ hrK hwK ?_
  obtain ⟨hb, hnv⟩ := hP.botVml
  have h1 := hwP.openMbCount_add hrc hb hnv
  have h2 := hwP.rlFreeCount_add (.inr hP) hrc
  have h3 := hwP.walkNodes_add_m10w3 hrc hb hnv
  have s1 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
  have s2 := Values.rlFreeCount_set (x := f') (List.getElem?_eq_getElem hk)
  have s3 := Values.walkNodes_set_m10w3 (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.openMbCount, Value.rlFreeCount, Value.walkNodes] at h1 h2 h3 ⊢
  by_cases h0 : c.openMbCount = 0
  · rw [show Values.openMbCount (vs.set k f') = Values.openMbCount vs by omega]
    refine .right _ ?_
    rw [show Values.rlFreeCount (vs.set k f') = Values.rlFreeCount vs by omega]
    exact .right _ (by omega)
  · exact .left _ _ (by omega)

/-- **The activation guard of a reservation in a fold's field is well formed and closed**
    (round m136D; the realization pass's argument `Env.resLeftReady_of_chain_m74D`, ported from
    `Tests/M135DCGuardScratch.lean`): from the content's typing `toBC v_c ≤ e` at any context and
    index, the guard `&∅ mut(τ_p | e)` is compatible with the well-formed `&∅ mut(τ_p | toBC v_c)`
    (`BC.Subtype.toCompat`), hence layout-well-formed and closed. Proves the former row
    `Env.ProgressOpen.realizeActDeresFold` (deleted). -/
theorem Env.SimInvariantCore.guardOfCore_m136D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    {G : BC.LftCtx} {Α : BC.LftSet} {e : BC.Ty}
    (hsv : BC.Subtype D Δ.toBC G Α v_c.toBC e) :
    BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e) ∧ (BC.Ty.mutBorrow none τ_p e).Closed ∧
      BC.Compat D v_c.toBC e ∧ BC.Compat D e (latestFuture τ_f τs_l) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  have hw := (hnwf.weak hD).toBCWF
  simp only [Value.toBC] at hw
  obtain ⟨hpc, hpf, hwp, hwc, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
  have hce : BC.Compat D v_c.toBC e := hsv.toCompat hD hwc
  have hM0 : (BC.Ty.mutBorrow none τ_p v_c.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, by simp [BC.LftVar.ClosedIn]⟩
  have hcomp : BC.Compat D (.mutBorrow none τ_p v_c.toBC) (.mutBorrow none τ_p e) :=
    .mutBorrow (α := none) (β := none) rfl rfl (BC.Compat.reflOld rfl) hce
  exact ⟨(BC.Compat.wellFormedL_iff hD hcomp hM0.closed).mp hM0.toL,
    (BC.Compat.closed_iff hD hcomp).mp hM0.closed, hce, hce.symm.trans (hpc.symm.trans hpf)⟩

/-- **The activation guard, type level** (round m136D, port of `m135DB_guard_wf`): the guard
    type `&∅ mut(τ_p | e)` is well formed and closed, `e` well formed and compatible with `τ_p`,
    as soon as the content is below `e` (at any index) and the content and `τ_p` are well formed
    and compatible. -/
theorem guardWfTy_m136D (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {τ_c τ_p e : BC.Ty} (hwc : τ_c.WellFormed D Δ) (hwp : τ_p.WellFormed D Δ)
    (hcp : BC.Compat D τ_c τ_p) (hs : BC.Subtype D Δ Γ Α τ_c e) :
    BC.Ty.WellFormedL D Δ (.mutBorrow none τ_p e) ∧ (BC.Ty.mutBorrow none τ_p e).Closed ∧
      e.WellFormed D Δ ∧ BC.Compat D τ_p e := by
  have hwe : e.WellFormed D Δ := hs.wf_fwd hD hwc
  have hce : BC.Compat D τ_c e := hs.wf_compat hD hwc
  have hpe : BC.Compat D τ_p e := hcp.symm.trans hce
  have hw : (BC.Ty.mutBorrow none τ_p e).WellFormed D Δ :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpe, hwp, hwe, by simp⟩
  exact ⟨hw.toL, hw.closed, hwe, hpe⟩

/-- **A valid activation guard exists whenever a guard exists** (round m136D, port of
    `m135DB_guard_normalize`, `reports/m135D-part-B.md` B2): ending the dead lifetimes of `e`
    (`BC.Ty.EndLifetimes` at the same context) keeps the content's typing at a valid index and the
    guard's forgettability, and gives a valid type. `τ_c`, `τ_p` are their own endings. -/
theorem guardNormalizeTy_m136D (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {τ_c τ_p e : BC.Ty} (hΑ : ∀ β ∈ Α, BC.LftValid Γ β)
    (hwc : τ_c.WellFormed D Δ) (hwp : τ_p.WellFormed D Δ) (hcp : BC.Compat D τ_c τ_p)
    (hc₀ : τ_c.EndLifetimes D Γ τ_c) (hp₀ : τ_p.EndLifetimes D Γ τ_p)
    (hs : BC.Subtype D Δ Γ Α τ_c e)
    (hf : BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e)) :
    ∃ e', BC.Subtype D Δ Γ Α τ_c e' ∧
      BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e') ∧ e'.ValidLifetimes Γ ∧
      e'.WellFormed D Δ ∧ BC.Compat D τ_p e' ∧ BC.Compat D e e' := by
  obtain ⟨hwm, hcl, hwe, -⟩ := guardWfTy_m136D hD hwc hwp hcp hs
  obtain ⟨e', he⟩ := BC.Ty.existsEndLifetimes hD Γ e hwe
  have hs' : BC.Subtype D Δ Γ Α τ_c e' :=
    BC.Subtype.endLifetimesCtx_alpha hD (BC.EndCtx.refl Γ)
      (fun β hβ => BC.LftCtx.endLft_eq_self (hΑ β hβ)) hs hwc hc₀ he hwe.closed
  have hw : (BC.Ty.mutBorrow none τ_p e).WellFormed D Δ := hwm.toWF hcl
  have hend : (BC.Ty.mutBorrow none τ_p e).EndLifetimes D Γ (.mutBorrow none τ_p e') :=
    .mutBorrowDead (α := none) rfl rfl (.emptyDead rfl) hp₀ he
  have hf' := BC.Forgettable.endLifetimesCtx hD (BC.EndCtx.refl Γ) hf hw hend
  have hg := guardWfTy_m136D hD hwc hwp hcp hs'
  exact ⟨e', hs', hf', he.allValid_right, hg.2.2.1, hg.2.2.2,
    ((he.wellFormedL_compat hD hwe.closed).2 hwe.toL)⟩

/-- **A valid activation guard for a reservation in a fold's field** (round m136D,
    `reports/m135D-part-B.md` B4, the corrected statement of the former row
    `Env.ProgressOpen.realizeActArlRoute`, which asked the validity of an arbitrary guard and is
    false for an adversarial one, `m135DB_guard_invalid`): from a guard `e` (the content below `e`
    at a valid index `Α`, the guard forgettable), a VALID guard `e'` with the same facts and the
    ARL leaf's compatibilities. The stored types `toBC v_c` and `τ_p` are valid and well formed,
    hence their own endings. -/
theorem Env.SimInvariantCore.guardNormalize_m136D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    {Α : BC.LftSet} (hΑ : ∀ β ∈ Α, BC.LftValid (Env.hctx Γ Ω) β) {e : BC.Ty}
    (hsv : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α v_c.toBC e)
    (hfv : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e)) :
    ∃ e', BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α v_c.toBC e' ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e') ∧
      BC.Compat D e' (latestFuture τ_f τs_l) ∧ BC.Compat D τ_p e' ∧ e'.WellFormed D Δ.toBC ∧
      e'.ValidLifetimes (Env.hctx Γ Ω) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  unfold Value.WellFormed at hnwf
  obtain ⟨-, -, -, hvc, hct, -, -, -, -, hwp, -, -⟩ := hnwf
  have hwvc := hvc.weak hD
  have hτc : v_c.toBC.WellFormed D Δ.toBC := hwvc.toBCWF
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  have hrAll : Read root (Q ++ .field k :: P) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hal := (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  simp only [Value.AllValidLifetimes] at hal
  obtain ⟨-, -, -, -, hvcl, hvp, -, -⟩ := hal
  have hvcv : v_c.toBC.ValidLifetimes (Env.hctx Γ Ω) := toBC_allLive hwvc hvcl rfl
  have hc₀ : v_c.toBC.EndLifetimes D (Env.hctx Γ Ω) v_c.toBC :=
    BC.Ty.EndLifetimes.refl_of_noLifetime hD
      (BC.Ty.ValidLifetimes.noLifetimeFor_of_closed _ hvcv (hτc.closed _)) hτc
  have hp₀ : τ_p.EndLifetimes D (Env.hctx Γ Ω) τ_p :=
    BC.Ty.EndLifetimes.refl_of_noLifetime hD
      (BC.Ty.ValidLifetimes.noLifetimeFor_of_closed _ hvp (hwp.closed _)) hwp
  obtain ⟨e', hs', hf', hve, hwe, hpe, -⟩ :=
    guardNormalizeTy_m136D hD hΑ hτc hwp hct hc₀ hp₀ hsv hfv
  obtain ⟨-, -, -, hL⟩ := hc.guardOfCore_m136D hk hb hQ hrK hP hrN hs'
  exact ⟨e', hs', hf', hL, hpe, hwe, hve⟩

/-- The promise of a live reservation read along a loan spine of a fold anchor's field is well
    formed (round m329A; the first lines of `Env.SimInvariantCore.guardNormalize_m136D`). -/
theorem Env.SimInvariantCore.resPromWf_m329A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) :
    τ_p.WellFormed D Δ.toBC := by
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
  obtain ⟨-, -, -, -, -, -, -, -, -, hwp, -, -⟩ := hnwf
  exact hwp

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

/-- **G-IFHC at a current-frame binding** (round m440B): the walk gate selects the hidden-unprotected
    FKS subjects off the folds hiding their chain on the anchor's spine, and the hidden `∅`-viewed
    borrows. -/
theorem Env.WalkGate.curNH_m440B {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat}
    {root : Value} {Q : PathElems} {α₀ : Lifetime} {α : Option Lifetime}
    (hi : i < Ω.curFrame.bindings.length) (h : Env.WalkGate D Γ Tr Ω i root Q α₀ α) :
    (α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
        ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ [.field 0]⟩ α₀) ∨ (α = none ∧ α₀ ∈ Ω.hidden) := by
  have hoff : ∀ d, Ω.curFrame.bindings.length ≤ Call.Env.outOffset (d + 1) Ω := fun d => by
    simp only [Call.Env.outOffset]
    omega
  rcases h with ⟨hge, -⟩ | ⟨d, hd, -⟩ | ⟨h, hnh⟩ | ⟨hge, -⟩ | h
  · exact absurd hge (by omega)
  · exact absurd (le_trans (hoff d) hd) (by omega)
  · rcases h with h | ⟨ho, -⟩
    · exact .inl ⟨h, hnh⟩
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

/-- **A property of some path holds at a shortest prefix** (round m454A, `reports/bc3-wA-m454.md`
    cp. 3, fix (b)): no strict prefix of that one has it. -/
theorem List.exists_minPrefix_m454A {α : Type} (P : List α → Prop) :
    ∀ (n : Nat) (W : List α), W.length ≤ n → P W →
      ∃ W₀ Z, W = W₀ ++ Z ∧ P W₀ ∧ ∀ W₁ Z₁, W₀ = W₁ ++ Z₁ → Z₁ ≠ [] → ¬ P W₁
  | 0, W, hn, hP => by
      have hW : W = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hn)
      subst hW
      refine ⟨[], [], rfl, hP, fun W₁ Z₁ h hZ _ => hZ ?_⟩
      exact (List.append_eq_nil_iff.mp h.symm).2
  | n + 1, W, hn, hP => by
      by_cases hs : ∃ W₁ Z₁, W = W₁ ++ Z₁ ∧ Z₁ ≠ [] ∧ P W₁
      · obtain ⟨W₁, Z₁, rfl, hZ, hP₁⟩ := hs
        have hl : W₁.length ≤ n := by
          have := List.length_pos_iff.mpr hZ
          simp only [List.length_append] at hn
          omega
        obtain ⟨W₀, Z, rfl, hP₀, hmin⟩ := List.exists_minPrefix_m454A P n W₁ hl hP₁
        exact ⟨W₀, Z ++ Z₁, by simp, hP₀, hmin⟩
      · exact ⟨W, [], by simp, hP, fun W₁ Z₁ h hZ hP₁ => hs ⟨W₁, Z₁, h, hZ, hP₁⟩⟩

/-- **An outermost trigger** (round m454A, `reports/bc3-wA-m454.md` cp. 3, fix (b) for row
    `Env.ProgressOpen.candidateT_m206C`): a trigger subject of the walk at `⟨i, W⟩` has one at a
    prefix of `W` in the same binding with no trigger strictly above it on its path. A site realized
    at a prefix of an outermost trigger crosses no trigger, so a trigger is never crossed by such a
    step (a crossing is where its forgettability can be lost, m451A's counter-shape). Not yet read by
    the dispatcher `Env.postWalk_progress_m7w3`. -/
theorem Env.walkTrig_outermost_m454A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat} {W : PathElems}
    (h : Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W) :
    ∃ W₀ Z, W = W₀ ++ Z ∧ Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W₀ ∧
      ∀ W₁ Z₁, W₀ = W₁ ++ Z₁ → Z₁ ≠ [] → ¬ Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W₁ :=
  List.exists_minPrefix_m454A (fun W' => Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W') W.length W
    le_rfl h

/-- **A failing IFR subject of the trigger cover is a TR trigger** (round m471B). -/
theorem Env.walkTrig_of_member_m471B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat}
    {Z : PathElems} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hs : Env.TrigSubj_m466B Γ Ω ⟨i, Z⟩ x root ℓ α₀ α τ_p_0 τ_p w)
    (hifr : Ω.InsideFoldedRevealable_m140D ⟨i, Z⟩ α₀)
    (hR : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) : Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i Z := by
  obtain ⟨hcur, hget, hrr, -, hal, hα₀, hα₀p⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hi : i < Ω.curFrame.bindings.length := by
    simp only [Env.OutsideCurFrame] at hcur
    omega
  exact .inr (.inl ⟨ℓ, α₀, some α, τ_p_0, τ_p, w, .base hl hrr,
    Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hα₀, hα₀p⟩,
    Value.PinnableAlong.not_ifhc_m437A (π := ⟨i, Z⟩) hget hal, hi, hifr, hR⟩)

/-- **A location none of whose `deref`-prefixes is a trigger is safe** (round m471B): a failing IFR
    subject crossed there would be a TR trigger. -/
theorem Env.crossSafeF_of_noTrig_m471B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat}
    {L : PathElems}
    (hno : ∀ Z P₂, L = Z ++ .deref :: P₂ → ¬ Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i Z) :
    Env.CrossSafeF_m471B D Δ Γ Ω i L :=
  fun Z P₂ _ _ _ _ _ _ _ _ hL hs hifr hR => (hno Z P₂ hL (Env.walkTrig_of_member_m471B hs hifr hR)).elim

/-- **A location at a prefix of an outermost trigger is safe** (round m471B): its `deref`-prefixes
    are strict prefixes of the trigger, where no trigger lies. -/
theorem Env.crossSafeF_of_outermost_m471B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat}
    {W L Y : PathElems}
    (hout : ∀ W₁ Z₁, W = W₁ ++ Z₁ → Z₁ ≠ [] → ¬ Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W₁)
    (hW : W = L ++ Y) : Env.CrossSafeF_m471B D Δ Γ Ω i L :=
  Env.crossSafeF_of_noTrig_m471B (Ω₀ := Ω₀) fun Z P₂ hL =>
    hout Z (.deref :: P₂ ++ Y) (by rw [hW, hL]; simp) (by simp)

/-- **Below an outermost trigger with a dead-good node at a visible prefix** (round m471B): the
    location one `deref` below the trigger is safe — the trigger itself is covered by G_vis, its
    strict prefixes are no triggers. -/
theorem Env.crossSafeF_trigDeref_m471B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat}
    {W : PathElems} {x : String} {root : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hout : ∀ W₁ Z₁, W = W₁ ++ Z₁ → Z₁ ≠ [] → ¬ Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W₁)
    (hg : Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root W) :
    Env.CrossSafeF_m471B D Δ Γ Ω i (W ++ [.deref]) := by
  intro Z P₂ x' root' ℓ α₀ α τ_p_0 τ_p w hL hs hifr hR
  have hroot : root' = root := by
    obtain ⟨-, hget, -⟩ := hs
    rw [hb] at hget
    exact (Prod.mk.inj (Option.some.inj hget)).2.symm
  subst hroot
  rcases List.append_eq_append_iff.mp hL with ⟨a', rfl, ha'⟩ | ⟨c', hWc, hc'⟩
  · cases a' with
    | nil => simpa using hg
    | cons e a'' => simp at ha'
  · cases c' with
    | nil =>
        simp only [List.append_nil] at hWc
        subst hWc
        exact hg
    | cons e c'' =>
        exact (hout Z (e :: c'') hWc (by simp)
          (Env.walkTrig_of_member_m471B (Ω₀ := Ω₀) hs hifr hR)).elim

/-- A forgettability-transparent path crosses no mutable borrow. -/
theorem Value.FSpine_m404B.noMB_m471B : ∀ {N : Value} (R : PathElems) {S : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
    N.FSpine_m404B (R ++ .deref :: S) → Read N R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → False
  | N, [], S, ℓ, α₀, α, τ_p_0, τ_p, w, hfs, hr => by
      cases Read.det hr (.base rfl rfl)
      exact hfs
  | N, e :: R, S, ℓ, α₀, α, τ_p_0, τ_p, w, hfs, hr => by
      obtain ⟨c, hc, hfc⟩ := Value.FSpine_m404B.cons_child hfs
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [hc] at hc'
      obtain rfl := Option.some.inj hc'
      exact Value.FSpine_m404B.noMB_m471B R hfc hr'

/-- **A safe location extended along a forgettability-transparent path is safe** (round m471B). -/
theorem Env.crossSafeF_fspine_m471B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {L R₁ : PathElems} {x : String} {root N : Value} (h : Env.CrossSafeF_m471B D Δ Γ Ω i L)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hrN : Read root L N) (hfs : N.FSpine_m404B R₁) :
    Env.CrossSafeF_m471B D Δ Γ Ω i (L ++ R₁) := by
  intro Z P₂ x' root' ℓ α₀ α τ_p_0 τ_p w hL hs hifr hR
  rcases List.append_eq_append_iff.mp hL with ⟨a', rfl, ha'⟩ | ⟨c', hLc, hc'⟩
  · exfalso
    obtain ⟨-, hget, hrr, -⟩ := hs
    rw [hb] at hget
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget)
    obtain ⟨N', hN', hrY⟩ := Read.split hrr
    obtain rfl := Read.det hN' hrN
    rw [ha'] at hfs
    exact Value.FSpine_m404B.noMB_m471B a' hfs hrY
  · cases c' with
    | nil =>
        exfalso
        simp only [List.nil_append] at hc'
        simp only [List.append_nil] at hLc
        subst hLc
        obtain ⟨-, hget, hrr, -⟩ := hs
        rw [hb] at hget
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget)
        obtain rfl := Read.det hrr hrN
        rw [← hc'] at hfs
        exact Value.FSpine_m404B.noMB_m471B [] hfs (.base rfl rfl)
    | cons e c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, rfl⟩ := hc'
        exact h Z c'' x' root' ℓ α₀ α τ_p_0 τ_p w hLc hs hifr hR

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

/-- **The leaf path of a realized site is unburied** (round m298B, the step clause
    `Env.WalkPathUnburied_m298B` at every prefix of the site path, endpoint included): its
    `BelowBotD` half from `hnb` (closed under extension, `Value.BelowBotD.append_m208A`), its
    activated-content half from the trigger subject (`Env.WalkTrigSubj_m140D.notArb_m208A`). -/
theorem Env.WalkPathUnburied_m298B.of_siteOnTrigger {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat}
    {x : String} {root : Value} {Qs : PathElems}
    (hst : Env.SiteOnTrigger_m140D D Δ Γ Ω₀ Ω i root Qs)
    (hb : Ω.bindings[i]? = some (.named x, root))
    (hnb : ¬ (Ω.curFrame.bindings.length ≤ i ∧ root.BelowBotD D Qs)) {E : Prop} :
    Env.WalkPathUnburied_m298B D Ω i root Qs E := by
  intro hi L₁ S hL _
  obtain ⟨Z, ht, -, -⟩ := hst
  refine ⟨fun h => hnb ⟨hi, hL ▸ h.append_m208A S⟩, fun h => ht.notArb_m208A hb hi ?_⟩
  rw [hL]
  simpa [List.append_assoc] using h.append_m208A (S ++ Z)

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
  rcases hleaf with hdw | ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ', α₀', α', τ_p', v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · exact key hdw.counts.1
  · exact key rfl
  · rcases hArb with (⟨_, _, _, he⟩ | ⟨_, _, he⟩) | ⟨a, τ_p₁, β', τ_f₁, c₀, rfl⟩
    · cases he
    · cases he
    · simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.actSet] at hwK
      /- content level: the de-reservation along a loan spine -/
      have hm₁ := hwP.openMbCount_add hrM hPf.bot_not_mem (Value.FoldedSpineAlong.noVml hPf)
      have hr₁ := Write.rlFreeCount_add hwP (.inr hP) hrM
      simp only [Value.openMbCount, Value.rlFreeCount] at hm₁ hr₁
      /- root level: the activated reserved borrow keeps its holder bit `0` -/
      have hm₂ := hwK.openMbCount_add hrK hQ.bot_not_mem (Value.FoldedSpineAlong.noVml hQ)
      have hr₂ := Write.rlFreeCount_add hwK (.inl fun old ho => by cases Read.det ho hrK; rfl) hrK
      simp only [Value.openMbCount, Value.rlFreeCount] at hm₂ hr₂
      have hmEq : out.openMbCount = root.openMbCount := by omega
      have hrLt : out.rlFreeCount < root.rlFreeCount := by omega
      have h1 := Env.openMbCount_update_eq hget hmEq
      have h2 := Env.rlFreeCount_update (out := out) hget
      unfold Env.WalkLex
      rw [h1]
      exact .right _ (.left _ _ (by omega))

/-- **The measure of a RAISE-DR step** (round m391A, R-DR1; m385I's `walkLex`): it lowers
    `openMbCount` (the leaf node `C` becomes a DMB, a header or stored-current raise creates no
    open borrow; `Value.RaiseDR_m385I.openMbCount_lt` at the anchor), the first component. -/
theorem Env.PostWalkStepRD_m385I.walkLex {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') :
    Env.WalkLex Ω' Ω := by
  obtain ⟨i, x, root, out, Q, K, K', P, C, -, hget, hQ, hrK, hwK, hrw, -, rfl, -⟩ := h
  have hlt₁ := hrw.openMbCount_lt
  have hlt : out.openMbCount < root.openMbCount := by
    have hbQ : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
    have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ)
    omega
  exact Prod.Lex.left _ _ (Env.openMbCount_update_lt hget hlt)

/-- **The LLBCα leaf of ARL-LIFT** (m138 part B's `m138DB_arlLift_leaf`), at ANY value index `V`
    and loan set `Λ` the ids of `L` are fresh for: no index transfer `Αn → V`. -/
theorem Subtype.arlLift_leaf_m140D {Δ : TyVarCtx} {Γ : BC.LftCtx} {V Αn : BC.LftSet}
    {Λ : Finset LoanId} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty}
    {v_c : Value} {vis : Bool} (L : List (LoanId × Option Lifetime))
    (hfresh : shrWrapFresh_m117C L Λ)
    (hnot : ∀ p ∈ L, p.1 ∉ (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).loanSet)
    (hcov : ∀ γ ∈ Αn, BC.LftDead Γ γ ∨ ∃ p ∈ L, p.2 = γ)
    (hcont : BC.Subtype D Δ.toBC Γ (BC.LftSet.filterLe Γ α Αn) v_c.toBC e)
    (hfv : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none τ_p e))
    (hcomp : BC.Compat D e (latestFuture τ_f τs_l)) (hpe : BC.Compat D τ_p e) :
    BC.Subtype D Δ.toBC Γ (shrWrapIdx_m117C L V)
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC
        (.mutLoan β (latestFuture τ_f τs_l)) ∧
      Subtype D Δ Γ V Λ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
        (Value.shrWrap_m117C L (.activatedResLoan none τ_p e β (latestFuture τ_f τs_l)
          (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))) := by
  have hre : BC.AlphaRetarget Γ (BC.LftSet.filterLe Γ α Αn)
      (BC.LftSet.filterLe Γ α (shrWrapIdx_m117C L V)) :=
    BC.AlphaRetarget.filterLe (BC.AlphaRetarget.insertMembers_m117C fun γ hγ =>
      (hcov γ hγ).imp id fun hp => mem_shrWrapIdx_m117C L V γ (.inr hp))
  have hcont' := hcont.retarget_alpha hre
  have h₁ : BC.Subtype D Δ.toBC Γ (shrWrapIdx_m117C L V)
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC
      (.resLoan none τ_p e β (latestFuture τ_f τs_l)) :=
    .resLoan (by simp [Value.toBC]) rfl (BC.LftLe.deadLe (.emptyDead rfl)) .refl .refl hcont' .refl
  have h₂ : BC.Subtype D Δ.toBC Γ (shrWrapIdx_m117C L V)
      (.resLoan none τ_p e β (latestFuture τ_f τs_l)) (.mutLoan β (latestFuture τ_f τs_l)) :=
    .resLoanActivate rfl rfl (by decide) (.emptyDead rfl) hcomp hfv
  exact ⟨h₁.trans h₂, Subtype.shrWrap_m117C L V Λ hfresh hnot
    (.activatedResLoanRight rfl (.emptyDead rfl) hpe hcomp (h₁.trans h₂))⟩

/-- **The ARL-LIFT step exists** at a live reservation of a walk anchor's field whose activation
    guard holds at the filtered index of ANY set `Αn` whose non-dead members are the lifetimes of
    `L` (fresh identifiers), given the field re-check of the rewritten field and the gate, spine
    and unburied facts (the rows `leafShared*`). -/
theorem Env.PostWalkStepAL_m140D.of_guard {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat}
    {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    {Αn : BC.LftSet} (L : List (LoanId × Option Lifetime))
    (hfresh : shrWrapFresh_m117C L Ω.loanSet) (hout : ∀ p ∈ L, p.1 ∉ Ω.loanSet)
    (hcov : ∀ γ ∈ Αn, BC.LftDead (Env.hctx Γ Ω) γ ∨ ∃ p ∈ L, p.2 = γ)
    (hLv : ∀ p ∈ L, BC.LftValid (Env.hctx Γ Ω) p.2)
    (hcont : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn)
      v_c.toBC e)
    (hfv : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hcomp : BC.Compat D e (latestFuture τ_f τs_l)) (hpe : BC.Compat D τ_p e)
    (hwe : e.WellFormed D Δ.toBC) (hve : e.ValidLifetimes (Env.hctx Γ Ω)) {f' : Value}
    (hwP : Write vs[k] P (Value.shrWrap_m117C L (.activatedResLoan none τ_p e β
      (latestFuture τ_f τs_l) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))) f')
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out) :
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
        (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
      (Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
          (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
          (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P) →
        Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) →
        Env.CrossedUnburied D Ω i root (Q ++ .field k :: P) →
        Env.WalkPathUnburied_m298B D Ω i root (Q ++ .field k :: P) True →
        Env.PostWalkStepAL_m140D D Δ Γ Tr Ω (Ω.update i out)) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hKRead : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) :=
    EnvRead.base (π := ⟨i, Q⟩) hl hrK
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append hKRead
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hrNE : EnvRead Ω ⟨i, (Q ++ [.field k]) ++ P⟩
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) := EnvRead.append hrf hrN
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hHLN : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrNE.hidden_subset η hη))
  obtain ⟨hvl, hwfK⟩ := hc.anchorFacts_m10w3 hget hQ hrK
  obtain ⟨hvp, hvL, hβ⟩ := hc.resValid_m14w3 hk hget hrK hrN
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hnwf := Value.WellFormed.read_at_spine hrN hwff (Value.LoanSpineAlong.foldedSpine P hP)
  obtain ⟨hN', hleaf⟩ := Subtype.arlLift_leaf_m140D (V := Value.alphaAt Γh ΑK vs[k] P)
    (Λ := Ω.loanSet) L hfresh (fun p hp h => hout p hp (hrNE.loanSet_subset h)) hcov hcont hfv
    hcomp hpe
  have hnwf' := hnwf.retarget (Α' := shrWrapIdx_m117C L (Value.alphaAt Γh ΑK vs[k] P))
    (BC.AlphaRetarget.of_subset fun γ h => mem_shrWrapIdx_m117C L _ γ (.inl h)) hHLN
  have hnwf₀ := hnwf
  unfold Value.WellFormed at hnwf₀
  obtain ⟨-, -, -, -, -, -, -, -, -, hwp, hwf', hws⟩ := hnwf₀
  have hwL : BC.Ty.WellFormed D Δ.toBC (latestFuture τ_f τs_l) := by
    rcases List.mem_cons.mp (latestFuture_mem τ_f τs_l) with he | hm
    · rw [he]
      exact hwf'
    · exact hws _ hm
  have harl : (Value.activatedResLoan none τ_p e β (latestFuture τ_f τs_l)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)).WellFormed D Δ Γh
      (shrWrapIdx_m117C L (Value.alphaAt Γh ΑK vs[k] P)) := by
    unfold Value.WellFormed
    exact ⟨.emptyDead rfl, .resLoan rfl hpe (hpe.trans hcomp) hwp hwe hwL, hnwf', hN'⟩
  have hxwf := Value.shrWrap_wf_m121D L _ harl
  have hsubf : Subtype D Δ Γh ΑK Ω.loanSet vs[k] f' :=
    Subtype.write_spine_at_m109C hD P hP (fun h => by cases h) hwff hrN hwP hrf.loanSet_subset
      hleaf
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD hsubf) hxwf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) ΑK f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    fun T_d hT hk' => ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat hsubf hD (hwff.weak hD)).2) (hfield T_d hT hk').1,
      hre T_d hT hk'⟩
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField_at_m109C hwfK hk hfty hwff'
    hKRead.loanSet_subset hsubf
  exact ⟨hwfK', fun hcr hspine hunb hlu =>
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, _, L, none, β, τ_p, e,
      latestFuture τ_f τs_l, f', hcr, hget, hQ, hrK, hwK, hwfK, hwfK', hP, hrN, hwP, hleaf,
      ⟨.inl rfl, hβ, hvp, hve, hvL⟩, hLv, hspine, hunb, hlu, trivial, rfl, hcur⟩⟩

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

/-- **The trans-free re-check premise of the rebuild** (round m329A; `Value.arlLift_H_m140D` in
    the trans-free judgement: Subtype-ReservedLoan-Left at the empty reservation,
    `arl_recheckH_m14w3`, then Subtype-SharedLoan-Subsumed at each wrap). -/
theorem Value.arlLift_HTF_m329A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Αn : BC.LftSet} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty}
    {v_c : Value} {vis : Bool} (L : List (LoanId × Option Lifetime))
    (hL : ∀ p ∈ L, ∃ δ ∈ Αn, BC.LftLe Γ p.2 δ) (hpe : BC.Compat D τ_p e)
    (hcomp : BC.Compat D e (latestFuture τ_f τs_l))
    (hfv : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none τ_p e))
    (hwp : τ_p.WellFormed D Δ.toBC) :
    ∀ t, BC.SubtypeTF D Δ.toBC Γ Αn (.mutLoan β (latestFuture τ_f τs_l)) t →
      BC.SubtypeTF D Δ.toBC Γ Αn
        (Value.shrWrap_m117C L (.activatedResLoan none τ_p e β (latestFuture τ_f τs_l)
          (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))).toBC t := by
  intro t ht
  rw [Value.shrWrap_toBC_m117C]
  exact shrWrapTy_subtypeTF_m117C (arl_recheckH_m14w3 hpe hcomp hfv hwp Αn t ht) L hL

/-- The wraps of ARL-LIFT for a finite index: fresh identifiers for its non-dead members. -/
theorem exists_arlLift_wraps_m140D (Γ : BC.LftCtx) (Αn : BC.LftSet) (Λ : Finset LoanId)
    (hΑ : ∀ γ ∈ Αn, BC.LftDead Γ γ ∨ BC.LftValid Γ γ) :
    ∃ L : List (LoanId × Option Lifetime), shrWrapFresh_m117C L Λ ∧ (∀ p ∈ L, p.1 ∉ Λ) ∧
      (∀ γ ∈ Αn, BC.LftDead Γ γ ∨ ∃ p ∈ L, p.2 = γ) ∧ (∀ p ∈ L, BC.LftValid Γ p.2) ∧
      ∀ p ∈ L, ∃ δ ∈ Αn, BC.LftLe Γ p.2 δ := by
  classical
  obtain ⟨L, hf, hmap, hout⟩ := exists_shrWrapFresh_m121D
    (Αn.toList.filter fun γ => ¬ BC.LftDead Γ γ) Λ
  have hmem : ∀ p ∈ L, p.2 ∈ Αn ∧ ¬ BC.LftDead Γ p.2 := fun p hp => by
    have : p.2 ∈ L.map Prod.snd := List.mem_map_of_mem hp
    rw [hmap] at this
    simpa using this
  refine ⟨L, hf, hout, fun γ hγ => ?_, fun p hp => ?_, fun p hp =>
    ⟨p.2, (hmem p hp).1, BC.LftLe.refl⟩⟩
  · by_cases hd : BC.LftDead Γ γ
    · exact .inl hd
    · have : γ ∈ L.map Prod.snd := by
        rw [hmap]
        simpa using ⟨hγ, hd⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp this
      exact .inr ⟨p, hp, rfl⟩
  · exact (hΑ p.2 (hmem p hp).1).resolve_left (hmem p hp).2

/-- **The descent state of the fold's own field re-check at a reservation** (the conclusion of
    the row `arlDescent_m140D`; `ζ = none` at every walk anchor,
    `Env.HiddenWf.foldAnchor_none_m139A`): the derivation's index `Αn`, the guard at ITS filtered
    index, the members of `Αn` dead or valid, and the rebuild of the field re-check for any node
    whose view is below every target of the activated view at `Αn`. Round m329A: the node's
    relation to the targets is trans-free (`BC.SubtypeTF`, the form the descent of
    `Cleanup/ArlDescent329.lean` rebuilds from; both readers supply it). -/
def Env.ArlDescent_m140D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (Q Q₁ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (k : Nat) (hk : k < vs.length)
    (α β : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (F : BC.Ty) : Prop :=
  ∃ (Αn : BC.LftSet) (e : BC.Ty),
    BC.Subtype D Δ.toBC Γh (BC.LftSet.filterLe Γh α Αn) v_c.toBC e ∧
    BC.Forgettable D Δ.toBC Γh ∅ false (.mutBorrow none τ_p e) ∧
    (∀ γ ∈ Αn, BC.LftDead Γh γ ∨ BC.LftValid Γh γ) ∧
    ∀ (u f' : Value),
      (∀ t, BC.SubtypeTF D Δ.toBC Γh Αn (.mutLoan β F) t →
        BC.SubtypeTF D Δ.toBC Γh Αn u.toBC t) →
      Write vs[k] Q₁ u f' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **From the descent state to the step** (the dispatch's ARL branch after W4): the descent
    state, the gate / spine / unburied facts for the written field, give an ARL-LIFT step lowering
    the measure. The guard is normalized to a valid one (`guardNormalize_m136D`) at the filtered
    derivation index. -/
theorem Env.PostWalkStepAL_m140D.of_descent {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hdesc : Env.ArlDescent_m140D D Δ (Env.hctx Γ Ω) root Q P T n αs τs vs ηs k hk α β τ_p v_c
      (latestFuture τ_f τs_l))
    (hgate : ∀ (u f' out : Value), Write vs[k] P u f' →
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out →
      (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ).WellFormed D Δ
        (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) →
      Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
          (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
          (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) (.field k :: P) ∧
        Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
          (.field k :: P) ∧
        Env.CrossedUnburied D Ω i root (Q ++ .field k :: P))
    (hlu : Env.WalkPathUnburied_m298B D Ω i root (Q ++ .field k :: P) True)
    (hsafe : Env.CrossSafeF_m471B D Δ Γ Ω i (Q ++ .field k :: P))
    (hHA : Env.WalkHA_m471B D Δ Γ Tr Ω) :
    ∃ Ω₂, Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω₂ ∧ Env.WalkLex Ω₂ Ω ∧
      (Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω₂) := by
  obtain ⟨Αn, e₀, hcont₀, hfv₀, hΑ, hreb⟩ := hdesc
  obtain ⟨e, hcont, hfv, hcomp, hpe, hwe, hve⟩ := hc.guardNormalize_m136D hk hget hQ hrK hP hrN
    (fun β hβ => .inr (BC.LftSet.mem_filterLe.mp hβ).1) hcont₀ hfv₀
  obtain ⟨L, hfresh, hout, hcov, hLv, hLle⟩ :=
    exists_arlLift_wraps_m140D (Env.hctx Γ Ω) Αn Ω.loanSet hΑ
  obtain ⟨f', hwP⟩ := read_write_exists hrN (Value.shrWrap_m117C L (.activatedResLoan none τ_p e β
    (latestFuture τ_f τs_l) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hre := hreb _ f' (Value.arlLift_HTF_m329A L hLle hpe hcomp hfv
    (hc.resPromWf_m329A hk hget hQ hrK hP hrN)) hwP
  obtain ⟨hwfK', hstep⟩ := Env.PostWalkStepAL_m140D.of_guard (Tr := Tr) hc hk hget hcur hQ hrK hP hrN L
    hfresh hout hcov hLv hcont hfv hcomp hpe hwe hve hwP hre hwK
  obtain ⟨hcr, hspine, hunb⟩ := hgate _ f' out hwP hwK hwfK'
  have hAL := hstep hcr hspine hunb hlu
  /- round m471B: the step is located at the field path, a safe location -/
  obtain ⟨hh, ha⟩ := hHA _ (.inr (.inr (.inl hAL)))
  exact ⟨_, hAL, hAL.walkLex, (Env.OrdStep_m466B.of_fieldLeaf_m471B hk (.inr (.inr (.inl hAL)))
    hget hQ hrK hwK hP hrN hwP (Value.subjBackR_shrWrapArl_m471B (Pc := []) L)
    (hcr.hx_m471B fun _ _ _ _ _ _ he => by cases he) hsafe hh ha).2⟩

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

/-- Proof-only (round m471B, `reports/bc3-wB-m471.md`): **a tied Dead-Right crossing at a SAFE
    location** — `Env.FoldDeadRightSomewhereT_m239B` in the binding `i` whose structural path
    `Q ++ field k :: Q₁` crosses no failing IFR subject without a dead-good node at a visible prefix
    (`Env.CrossSafeF_m471B`). The DEAD-RIGHT-F taken there writes at a prefix of that path, so it
    keeps the trigger cover. The dispatch tests this restricted form; the rows reading the negation
    are read also where only an unsafe tied crossing exists (its DEAD-RIGHT-F may cross a failing
    trigger covered only by its own forgettability, which the step can lose, m451A's KC). -/
def Env.FoldDRTSafe_m471B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (root : Value) : Prop :=
  ∃ (Q : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (hk : k < vs.length) (Q₁ : PathElems) (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    vs[k].StructAlong Q₁ ∧
    BC.SubtypeTF.DeadRightAlongT_m239B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁) ∧
    Env.CrossSafeF_m471B D Δ Γ Ω i (Q ++ .field k :: Q₁)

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

/-- Proof-only (round m7, w3): **the open cases of the walk's progress**
    (`Env.postWalk_progress_m7w3`, `reports/bc3-w3-m7.md`), each indexed by what it owes. -/
inductive Env.ProgressOpen (D : BC.DeclCtx) : Prop → Prop
  /-- **R-PROGRESS, the candidate step** (round m7: the former `Env.postWalk_progress_TODO` without
      the walk order, at the triggers T1–T3) (designs R27.36 §2.6, R27.37 §3, with the fixes of
      `reports/bc3-atk-r2736.md` and `reports/bc3-atk-r2737.md`; restates
      `Env.postWrapWalk_progress_TODO`, FALSE as stated). At every state `Ω₁` reached from the
      closing drop by any sequence of walk steps (`Env.PostWalkStep`: ⊥ or VML leaves, chain raises,
      F6″ de-reservations), if `Env.WrapDone` fails or an arrival trigger (`Env.WrapArrivalTrigger`)
      or a landing trigger (`Env.LandingTrigger`) remains, a walk step wraps a live mutable borrow
      (`Env.openMbCount` decreases) or de-reserves a live reservation keeping the open borrows
      (`Env.rlFreeCount` decreases; F6″ §9.3.5, the value-level fact is `Value.RaiseWrap.lex_lt`).
      Proof route (not mechanized):
      * site existence: by the landing lemma (`Env.outerLanding_cover`, R27.37 §2, from
        `loans_landed` with the Z0 disjunct), the trigger lies below a ⊥ that the landing walk of an
        anchor's assigned type reaches, possibly through type-level loan layers; the site lemma
        `Env.landingSite` takes the **outermost** witness (`Value.BelowBotD.outermost`, atk-r2737
        Y4/Y9) and dispatches at its first type-level `mut_loan ρ`: RightForget at a frozen or
        (enclosed, `Env.hiddenLayer_enclosed` — round 44, `reports/bc3-inv-p3drest.md` R1: in the
        **direct** form, a fold enclosing the leaf hides `ρ` itself, `Env.InsideFoldedHiding`; proof
        route its §1, P3R-1) hidden `ρ` gives a `leafVml`, a live layer or a dead `ρ` passes
        (`leafBot`, its field type walked by `Value.StructAtD D true` along a loan-spine path), and
        the chain's `adt` steps give the raises to the assigned headers (`Env.deepBot_chain`; valid,
        fix W1). Round 40 (`reports/bc3-atk-walkspine.md` §1.3, crate `AtkWS.act_bot`): a live
        `RL(true)` typed down to a `mut_loan ρ` (activation) is crossed by `Value.StructAtD`. F6″
        dispatch (`reports/bc3-design-f6b.md` §9.3.2) at the first **named** type-level `mut_loan ρ
        σ` on the outermost witness, at node `N`: RightForget → `leafVml`; Right over `N` with
        `Forgettable(true, N.toBC)` → `leafVml` (F-WKC4, by `Subtype.mono` and `Ctx.Le.kill_self`);
        Right over a non-forgettable `N` → descend (residue R-NF; its residue `rightLayerChain`
        deleted round 59 with TU-D); activation at a live `RL(true)`
        (`BC.SubtypeTF.resLoan_mutLoan_inv_ws`'s third case) → `leafRes` (`leafArl` when `filterLe ≠
        ∅`; round 47: both lower `Env.rlFreeCount`, `Value.RaiseWrap.lex_lt`). `∅` layers are passed
        (D1). A chain raise is a between-raise keeping every landing walk (round m244B; was
        F-WKC3′, exactly the parent crossing walk's assigned arguments; see `Value.RaiseWrap.step`);
        the step's crossed borrows are unburied (`Env.CrossedUnburied`, F-CK2 of
        `reports/bc3-atk-cnmk.md`: owed here, from the globally outermost witness
        `Value.BelowBotD.outermostGlobal`, CK-7; the former residue R-CNMK `crossedGatedProgress` is
        refuted, F-CK1);
      * the gate (`Env.WalkGate`): deep anchors by `Env.deepCrossFact` (after F1), (O)-class by TU,
        the dead hidden slice by `Call.Env.WrapCrossHAt`; on the outermost witness a `leafVml`
        crosses no subject (`Env.leafVml_crossesNoSubject`, atk-r2737 Y7);
      * order independence: (O)/(R) kept by the gate, defects monotone (a ⊥ or VML write only
        removes subjects), sites persist (`Forgettable.replace_bot`, `Forgettable.replace_vml`);
      * the kill-step halves of the arrivals at the landing write: `Env.killAtView_of_write`
        (atk-r2737 Y12; not `killStep_or_live`, which is a tautology at a live view). Premises
        (round 37, `reports/bc3-inv-walkcarry.md` §3.1, `reports/bc3-atk-walkcarry.md` §5): `hgroup`
        (a dying `α₀` is not frozen, so the landing slot is in I2's outer clause; WC14),
        `loans_landed` **at the End's entry `Ω₀`** (`hll₀`; at `Ω₁` it says nothing about a landing
        slot, WC9; round m98I: only its stored outer-frame clause `Env.LoansLandedOuter`, the one
        WC14 reads — the whole `sim_inv` at `Ω₀` is also a premise), read with `Value.BelowBotD.persist` along the phase and the walk — taken
        by the caller from `hinv`'s stored conjunct (`loansLandedOuter`, B8 in
        `MetadataChoice.lean`; round m127I: the base235-era "to be taken from `hinv` once the
        `sim_inv` field lands" is done; with the Z0 disjunct, without which it is FALSE on crate
        InvFH8 and this statement is vacuous), and P3D at the current walk state
        (`hP3₁`, the gate's (O) slice). Round 40: `Env.WalkSpineOk` is owed at outer-frame anchors
        only; its strict part there (the hard initial lifetimes of a crossed `RL(true)`) is to come
        from `loans_landed` extended to `RL(true)` hard lifetimes (w2) and `Value.BelowBotD.persist`
        with the global outermost witness — an obligation of this statement until then. Round 37:
        R-ITE and R-LOAN were reachable under the former `Value.BoxBorrowAlong` walk paths (crates
        CNMI, CNML of `reports/bc3-atk-walkcarry.md`, the statement FALSE as stated); the walk now
        follows `Value.LoanSpineAlong false` paths and the leaf's field type is walked by
        `Value.StructAtD D true`, so both crates have a step (atk §2, §3). Residues (UNKNOWN):
        R-live (G-17); R-ARL (landing slots landed only through activated content); R-HRF, narrowed
        to RightForget at a live, non-hidden, non-frozen `ρ` on the outermost witness (TRUE-argued
        vacuous, inv-walkcarry §3.2). **Verdict: UNKNOWN**, TRUE-argued modulo R-live and R-ARL.
        Round 59 (K11″ D8, K-WALK; `reports/bc3-atk-k11c.md` C9): P3D at the current walk state is
        `Env.P3DNext` (`hP3₁`, at the hidden-closed context `Γh`), and a subject still below a
        pending realization site (`¬ Env.NoPendingSubject`) is a trigger: the walk realizes that
        site next (F6″ dispatch); the measure is the existing lex pair (C9: `leafArl` lowers neither
        component, unchanged by K11″). Round m5 (w3, Route A′ of
        `reports/bc3-inv-siteinside-m4.md`): a walk step now carries the walk order
        `Env.WalkNoSiteAbove` (no pending RightForget or activation site, `Value.PendingSiteRA`,
        strictly above a position the step writes), so this statement owes the
        **outermost-site-first** dispatch: a candidate leaf or chain below such a site is replaced
        by the step realizing the outermost one (a VML leaf at a RightForget site — the site's
        `SubtypeTF (mutLoan ρ σ) τQ` inverted to the type-level `mut_loan` the leaf's field-type
        walk stops at, `Forgettable(true, N)` and `LftLive ρ` from the site, `WalkLeafOk`'s
        frozen-or-hidden `ρ` as for every VML dispatch; a de-reservation or an ARL wrap at an
        activation site, the existing F6″ dispatch). Dead-Right and dead-borrow-type sites are not
        in the order (no step realizes them). Verdict unchanged: **UNKNOWN**, TRUE-argued modulo
        R-live, R-ARL and the realizability of the outermost RightForget site (the inversion above,
        not mechanized). Round m7 (`reports/bc3-w3-m7.md`): the walk order and T4 are split off
        (`realizeRF`, `realizeAct`); this constructor owes a step **without** the walk order
        (`Env.PostWalkStepW`, with the realization dispatch `Env.WalkRealizeOk` of round m8) at
        the triggers T1–T3, its measure the lex triple `Env.WalkLex` (the pair alone fails on a
        VML realizing a RightForget site over a node with no open borrow). Verdict: **UNKNOWN**,
        TRUE-argued modulo R-live and R-ARL. Round m22 (w3, `reports/bc3-w3-m22.md`): owed only
        when **no pending RightForget or activation site** is left in any binding of `Ω₁`
        (`hnoRA`; otherwise `Env.postWalk_progress_m7w3` realizes the outermost one,
        `Env.progress_of_siteRA_m7w3`), and the walk order `Env.WalkNoSiteAbove` of the step is
        then proved from `hnoRA` (no step needs the outermost-site-first replacement). So the
        dispatch's VML leaves (RightForget at a live `ρ`), de-reservations and ARL wraps
        (activation) are no longer owed here: they realize `Value.SiteRF`/`Value.SiteAct` sites,
        which `hnoRA` excludes up to the site's own premises (the killed subtyping `N ≤ σ` and
        `Forgettable(true, N)`, which the dispatch derives as for `realizeRF`). What remains is a
        ⊥ leaf (`Value.RaiseWrap.leafBot`, possibly below raises) at the first type-level ⊥ of
        the outermost landing witness, crossing only `∅`, dead and live-Right layers, with its
        premises: the gate's crossing fact, the spine and unburied facts (as `leafShared`;
        round m30: for a ⊥ leaf only the spine's **strict** part, `Env.WalkSpineOkL_m30w3`, the
        wrapped node's own hard lifetimes are no longer asked), and the
        trigger's slot not landed only through activated content (R-ARL; round m32: vacuous —
        no trigger instance lies in activated content, the `¬ WrapDone` trigger's subjects being
        `InsideFoldedNotHiding`, which `Env.not_insideFoldedNotHiding_of_arl` excludes there, the
        landing trigger excluding it by definition). Round m24: the ⊥
        leaf condition `Env.WalkLeafOk (.bot _)` is dropped (`True`; its only reader, P37, does
        not see a node below an LLBCα `⊥`). Verdict: **UNKNOWN**, TRUE-argued modulo G-17's
        R-live. Round m45: the landing trigger's slots are drop-robust (`Env.LandingSlot` at the
        coordinates after the closing drop, `Value.HiddenShrErase_m45w3`); the walk's landing at
        such a slot is the one at an unshifted slot, read at the shifted path. Round m47: the
        slots also cover reserved-loan places of the phase entry (`Value.SlotLoanAt_m47w3`,
        atk-hrb K4), and follow the run's `deref` → `cycle` turns. Round m132D
        (`reports/bc3-wI-m130.md` plan R1, part D checkpoints D2/D6): the premise "P3D at the
        current walk state" (`hP3₁`, `Env.P3DNext`) is **no longer supplied** — its producer, B8's
        P3DK / P3DNext thread (TCP-S and the landing half across the End run, the walk transports),
        had no proved consumer and is parked (`Env.P3DParked_m132D`, `Env.WalkParked_m132D`). So
        this row now owes, for the gate's (O) slice, the promise / landing facts **at the walk
        state itself**, from what it has: `sim_inv` and `Env.LoansLandedOuter` at the End's entry
        `Ω₀`, the End run and the walk's reachability (`Env.ProgressPremises`). Nothing is lost
        (the parked thread derived exactly that from the same premises); the T4 trigger
        (`¬ Env.NoPendingSubject`) is dropped with it. Verdict unchanged: **UNKNOWN**. Round
        m136D (`reports/bc3-wD-m135.md` plan P1): the conclusion no longer carries
        `Env.WalkRealizeOk` (the walk order is no longer part of `Env.PostWalkStep`; no proved
        lemma read it), and the arrival trigger T2 (`Env.WrapArrivalTrigger`) is dropped: it fed only
        the conclusion `Env.WrapDoneArrivals` of `Env.postPhaseWalk_kit`, which its only caller (B8)
        discarded (`reports/m135D-part-C.md` S-c). Both make the row weaker. Verdict unchanged:
        **UNKNOWN** (`reports/m135D-part-D.md` D1: the route's lemmas do not exist; the
        `Env.FksV2Deltas` half of `¬ Env.WrapDone` is an unstated debt, suspect inside ARB
        content). Round m136D (plan P2): (1) the trigger is `¬ Env.WrapDoneL` (the TC-L half of
        `Env.WrapDone`) or the landing trigger: the `Env.FksV2Deltas` half is split off as the
        row `fksDeltas_m135D` (it is not a walk matter: at a fold-free state no walk step exists,
        `reports/m135D-part-D.md` D1.2); (2) `hnoRA` ranges over the realizable sites of named
        bindings (`Value.RealizableSiteRA_m135D`), the only sites the dispatch realizes. With (2)
        the row is owed at more states (a non-realizable pending site no longer exempts it): at a
        Z0 landing slot (a hidden `α₀` typed by a hiding fold's own loan, no `⊥`) the row must take
        the VML itself when the site is not realizable (`reports/m135D-part-D.md` D1.4). The fully
        trigger-driven form (RA leaves on the trigger's own witness only) is left to an
        investigator (m135 plan item 6(a)). Verdict: **UNKNOWN**. Round m141A (W3a of
        `reports/bc3-wD-m140.md`): the trigger is `¬ Env.WrapDoneRW_m140D` (the TC-L half and
        the walkable part of (R), `Env.FksV2RW_m140D`: a failing hidden unprotected subject at an
        IFR position of the current frame, possibly below an activated reserved borrow with a
        fold in between — shape TC3-ARB(b), where m140D part A kernel-checked a full
        `Env.PostWalkStepW` ⊥ leaf at the innermost fold) or the landing trigger restricted to
        IFNH subjects (`Env.LandingTriggerI_m140D`, which implies `Env.LandingTrigger`). New debt
        against the m136D form: the ⊥-landing argument at the TR subjects. Verdict:
        **UNKNOWN**. Round m141A (W3b; m140D's `Row_candidateT_m140D`): renamed `candidateT`
        and made **trigger-driven**: the row is owed at ONE trigger subject
        (`Env.WalkTrigSubj_m140D`: T1 — a failing TC-L subject, IFNH —, TR — a failing (R)
        subject at an IFR position of the current frame —, or T3 — a live-viewed IFNH borrow
        below an outer landing slot) of a named binding `i`, when NO realizable site lies at a
        prefix of the subject's own path (`hno`; otherwise `Env.postWalk_progress_m7w3` realizes
        the outermost such site, `Env.SiteOnTrigger_m140D`). Before, it was owed only when no
        realizable site existed in ANY binding (`hnoRA`) but at any trigger; now it is owed at
        more states (a site elsewhere no longer exempts it) and at the subject's own path only.
        Verdict: **UNKNOWN** (the ⊥-landing argument, not mechanized, at T1, TR and T3).
        Round m208A (repair of `reports/bc3-wC-m206.md` cp. 5, m206C's `Env.CandidateTRow_m206C`;
        renamed `candidateT_m206C`): `hno` weakened from "no realizable site at a prefix of `W`"
        to "every realizable site at a prefix of `W` is deep below a `⊥` of an outer binding"
        (`Env.postWalk_progress_m7w3` now reads this row also when the outermost realizable site
        on the trigger's path is buried, where no realization can be justified: crate KU2,
        `Tests/M206CKU2Scratch.lean` in `w4`, a RightForget site deep below the bare `⊥` cover of
        an outer binding's field). Weaker premise, the row is owed at more states. At KU2 the
        expected step is the `⊥` leaf at the cover (it crosses no borrow; argued, m206C cp. 5).
        Verdict: **UNKNOWN** (as before; not known false at any reachable state).
        Round m237A ((R-a′), `reports/bc3-wC-m235.md` TOP 3): the landing walk takes `tyIte` at a
        conditional value too, so "deep below a `⊥`" holds at more states and `hno` more often:
        the row is owed also where the only burial of the outermost realizable site is a `tyIte`
        at a conditional value (before, the realization branch took those states). Not shown
        false there; verdict unchanged, **UNKNOWN**.
        **Round m239B — finding of `reports/bc3-wI-m236.md` (2, cp. 3), recorded, not repaired:
        verdict FALSE at crate KRES JOINTLY with row `Env.WalkOpen.walkCarry_m139A`; under
        investigation.** At KRES (a trigger subject in the content of a live outer reservation
        `RL(true)` whose landed content is deep below the `⊥` of the header's reserved-loan current;
        `Tests/M236IKRESScratch.lean` in `int`) no realizable site lies on the trigger's path, so
        this row is read; the only walk step there is the `⊥` leaf below the reservation, and
        `walkCarry_m139A` is false at that step (the reservation's cover holds before and fails
        after). The two rows cannot both hold as stated at KRES; m234I's repair (NR) removes the
        step and makes THIS row false at its use instead. Needs design (m236I cp. 3, options 1–2).
        Round m244B (`reports/bc3-wC-m242.md` P1): the existential now ranges over CORRECTED chain
        steps — a chain raise is a between-raise satisfying clause 4 (`Value.RaiseLocal_m224B`
        at the raised inner fold), not the exact raise to the assigned header. The route "the
        chain's `adt` steps give the raises to the assigned headers" becomes: some between-raise
        typing the leaf and keeping every landing walk exists (EX-BETWEEN,
        `Value.BetweenRaiseExists_m242C`: TRUE-argued for Dead-Right erasures, UNKNOWN for
        reservation typings; fallback: bury first, a `leafBot` at the old burying position).
        Verdict unchanged.
        Round m298B (`reports/bc3-wB-m298.md`): `Env.PostWalkStepW` gained the clause
        `Env.WalkPathUnburied_m298B` (the strict prefixes of the leaf path unburied at an outer
        anchor; for a `⊥` leaf the endpoint is not asked), so this row's conclusion owes it too
        (statement text unchanged, conclusion stronger). TRUE-argued for the intended step: the `⊥`
        leaf sits at the `⊥` of the globally outermost landing witness
        (`Value.BelowBotD.outermostGlobal`: a strict prefix that were `BelowBotD` would give a
        shorter `⊥`), and a trigger subject of an outer binding enters no activated content
        (`Env.WalkTrigSubj_m140D.notArb_m208A`). Verdict unchanged: **UNKNOWN**.
        Round m301B (docstring only; `reports/bc3-wC-m296.md` cp. 4, `reports/bc3-wI-m299.md`
        cp. 3): the argued route above ("the trigger lies below a `⊥` the landing walk reaches") is
        NOT how the row holds at crate KD5: there the trigger (the callee member borrow
        `MB(ℓt, m, r, …)` arrived in the content of the caller reservation at an outer slot) is
        exposed, below no `⊥`; the step that exists is a `leafRes` de-reservation of that arrived
        reservation `RL(true, ℓ0, p, p, …)` → `RL(false, ℓ0, p, ∅, …)` (its LLBCα subtyping in any
        context, `kd5_leafRes_subtype`; the result unexposed and no trigger, `kd5_res_unexposed`;
        the other conjuncts argued). So the row is plausibly TRUE at KD5 by that route (m299I);
        verdict unchanged: **UNKNOWN**. 
        Round m312A (`reports/bc3-wA-m312.md`, F1 of `reports/bc3-wC-m308.md`): the step
        relation's new conjunct `Env.WalkNamed_m312A` is owed implicitly by this row (the only
        producer of chain steps): a VML leaf's `ρ` hidden or named at an exposed strict prefix of
        the leaf path, and, at a chain step, no new lifetime named at an exposed position. TRUE-argued
        for the intended step (a direct `⊥` leaf: no VML, no chain; the clause is then
        `Env.WalkNamed_m312A.of_direct_not_vml_m312A`); verdict unchanged: **UNKNOWN**.
        **Round m322B (`reports/bc3-wB-m322.md`; plan items 2–3 of `reports/bc3-wI-m318.md`):
        split, arm (A) proved from its leaf premises.** The row now owes
        `Env.CandTOwed_m322B`: the step, OR — at a buried trigger of an outer binding whose
        landing witness is DIRECT (`Env.CandBuriedDirect_m322B`: anchored at the field of the
        trigger's own fold, the field type walked along a loan-spine prefix `S₁` of the field to a
        `⊥`, no strict prefix of that `⊥` buried) — the premises `Env.CandBotOwed_m322B` of the
        `⊥` leaf at that `⊥`, from which the step is PROVED (`Env.candidateT_buried_m322B`, by
        `Env.PostWalkStepW.of_bot_m318I`: the anchor facts, `hst`, the node's well-formedness,
        LLBCα forgettability, the re-check, `CrossedUnburied`, `WalkPathUnburied … False`, the
        measure are all derived). Weaker than before (the step alone satisfies it). What the row
        owes, by case: (A, direct) the BC leaf facts of the `⊥` (a stored type `τ_b`, BC
        forgettability of the node's view at `inside = false`, the BC field re-check), the gate's
        crossing fact `Value.WalkCrossTracked` (m318I cp. 4: argued, the (G) question on the way
        to a cover) and the strict spine condition (as `leafSharedOuter_m206C` (S)); TRUE-argued at
        KA, KU2, KV (m300C `botLeaf_forget` / `botLeaf_recheck` [K], m308C `ka_belowBot` [K]);
        (A, EX-BETWEEN) the outermost witness anchored at a fold strictly above the trigger's fold
        (m242C, UNKNOWN for reservation typings): the step; (B) an unburied T3 subject below an
        outer landing slot: the step (TRUE at KD9H by `leafRes` at the arrived reservation, m318I
        cp. 2 [K value facts]; route: KEY `Value.BelowBotD.write_noLiveRes_m318I` [K] and its
        contrapositive `Value.BelowBotD.write_breaks_m322B` [K] give a live reservation in the
        arrival, `Value.HoldsLiveRes.head_m322B` [K] its head; the slot's burial carried from the
        End's entry across the End run, and `leafRes`'s `hwfK'`, not done); T1 / TR subjects and
        current-frame bindings: the step. Verdict: **UNKNOWN** (not known false at any use).
        **Round m359B — crate KRT (`reports/bc3-wC-m358.md` finding 1, cp. 3–5): FALSE at a reachable
        use before this round, repaired by correction C2.** At KRT (an OUTER two-phase reservation
        `RL(true)` over a fold `W<&'b mut u32>{MB('b, …)}`, across a call whose callee runs
        `[fresh 'q]; [end 'q]`; BC acceptance `krt_bc` [K], `w4/…/Tests/M358CKRTCrateScratch.lean`)
        the UNTOUCHED RL head was an `Env.LandingSlot` ("gone" was only `¬ r.LoanAt P α₀`, vacuous
        at an RL / CRL / RB head), so the walk's `Done` failed at the walk start (`trigI` [K]), the
        only trigger was T3 at the outer `k`, no realizable site lay on its path, this row was read,
        and `Env.CandTOwed_m322B` was false there: no walk step of any kind exists at that state
        (m358C cp. 4 [A]) and the field type `&'b mut u32` walks to no `⊥`. C2 (round m359B):
        `Env.LandingSlot`'s "gone" is `¬ r.SlotLoanAt_m47w3 P α₀` (no slot head of `α₀` left);
        every producer re-proved (`Env.goneAtEnd_m49w3`, `Value.LoanBack_m183A`,
        `EnvWrite.notLoanAt_m163B`). Under C2 KRT's `k` holds no landing slot, no T3 subject, and
        the landing part of `Done` holds at KRT's walk start (`M359BKRT.noSlot`, `noT3`, `done_of`
        [K], `Tests/M359BKRTScratch.lean`): the row is no longer reached there. Verdict:
        **UNKNOWN** (no use known false; KRT's false instance removed).
        **Round m386B (plan P4 of `reports/bc3-wI-m381.md`, with `reports/bc3-wC-m383.md` cp. 2–3):
        restated on the narrowed trigger; KDR repaired; still FALSE at a use at crate KD3C.** (1)
        The row is read only at a CURRENT-frame binding (`hcur`; an outer trigger is refuted by
        `Env.WalkTrigSubj_m140D.outer_false_m358C` since round m364A), and its subject is m381I's
        reduced one (`Env.WalkTrigSubj_m140D.curView_m386B`, from the current frame's length at the
        walk state, B8's `Env.curLen_walkState_m386B`, and the walk state's
        `Env.FrozenKillStepsPreWrap`): `MB(ℓ, α₀, some a, τ_p_0, τ_p, w)` at `⟨i, W⟩`, IFR, `α₀`
        hidden unprotected, not in a fold hiding its chain, `w` typed at `τ_p` in `kill(α₀)` but not
        in `Γ^Ω` (T3 and the `∅` view are impossible there). (2) `hno` is "no realizable site at a
        prefix of `W`" (the outer burial disjunct of round m208A is vacuous at `hcur`). (3) New
        premise `hnT`: no fold of the binding has a tied Dead-Right crossing at any level of a field
        (`Env.FoldDeadRightSomewhereT_m239B`); the dispatch's no-site branch now tests it first and
        takes DEAD-RIGHT-F (`Env.progress_foldDRT_m239B`, gated, or row `deadRightUngated` through
        its site-free form). Before this round the row was **FALSE AT A USE at crate KDR**
        (m383C cp. 2, `w4/…/Tests/M383CKDRScratch.lean`: a current-frame hidden-unprotected `M` typed
        Dead-Right at its own level in a fold field, no realizable site on its path; the only step is
        DEAD-RIGHT-F at `M`, which is not a W step); at KDR `hnT` is false now and the row is not
        read. (4) The conclusion is ANY walk step lowering `Env.WalkLex` (was `Env.CandTOwed_m322B`,
        a W step or the outer-only arm (A)): weaker. Together the row only narrows. Verdict:
        **FALSE AT A USE at crate KD3C** (m383C cp. 3, `w4/…/Tests/M383CKD3CScratch.lean`, BC
        acceptance and type facts kernel-checked, the LLBCα trace argued): a current-frame
        hidden-unprotected `M` in a NESTED fold `k` whose header names the hidden `'j` (BC-invisible:
        the enclosing fold `kk` forgets `'j` by Dead-Right INSIDE its type-argument comparison) fails
        (R), its own header is bad (D3-cur), no realizable site and no tied Dead-Right crossing lie on
        its path, and NO walk step of any kind exists there (argued). Pending the step RAISE-DR (raise
        the nested header to the type the enclosing field assigns, then DEAD-RIGHT-F at `M`; m383C
        cp. 3, under design by investigator m385I). Elsewhere UNKNOWN (CUR-DESC of m381I cp. 4).
        **Round m396B (`reports/bc3-wB-m396.md`; R-DP and P6a of `reports/bc3-wI-m390.md`).** Three
        more premises: `hfks` (the walk state's pre-wrap FKS) and `hfv` (F‴ₕ at the walk state, B8),
        which give DP-CH (`Env.trigKillView_m396B`), and `hnR`: no RAISE-DR at a nested fold
        (`Env.RaiseDRSomewhereT_m396B`; the dispatch now takes it, `Env.PostWalkStepRD_m385I.of_raiseDRT_m396B`).
        KD3C is in that class (raise `[T] ↦ [T']` of `k` under `kk`, Dead-Right at `M` in the raised
        field typing, no borrow crossed), so the row is no longer read at KD3C. New finding (cp. 3–4 of
        the report): at the hand-derived walk state of crate KNF (KDR with a NON-forgettable live
        borrow `N` next to `M`'s loaned box, `k`'s header `S<&∅ mut (P | (N, ⊥(Box<u32>)))>`, its field
        typed by CONGRUENCE at the dead node, the `⊥` forgetting `M`'s own loan of `'j`) every premise
        holds and no walk step of any kind exists; no LLBCα subtyping of `M` can ever establish (R)
        (kernel-checked type facts, `Tests/M396BKNFTypesScratch.lean`). BC acceptance of KNF was NOT
        obtained (the BC tactic could not establish the `Forget-MB` endability side condition), so
        reachability is open; if reachable, the row and m385I's `RowCandRD` are FALSE there and no
        step kind repairs it (the invariant would have to). Verdict: **UNKNOWN**, false at the KNF
        state, reachability open.
        **Round m409B (`reports/bc3-wB-m409.md`; DG-port / DG-thread / DG-dispatch of
        `reports/bc3-wI-m403.md`, rounds 0–3 of `reports/bc3-wI-m405.md`): the dead-node case is
        read only at a non-endable entry root.** New premise `hdn`: if the trigger is in the
        dead-node class `Env.TrigDeadNode_m409B` (its path enters a field of a fold on a folded spine
        and reaches `M` structurally; the field's declared type reads a DEAD mutable-borrow type at
        `M`; the field is typed at the empty index) — KNF's class — then the binding's name `x` is
        NOT an endable entry root of the End (`Env.EntryEndableRoot_m409B`: some current-frame entry
        binding named `x` is not LLBCα-endable in `kill(Γ, Α)`). The dispatch refutes the class at an
        endable entry root by DEAD-GOOD (`Env.trigDeadNode_false_m409B`: the End's BC image endable
        at the root, `Env.DeadGoodW_m403I` from B8, dead-good down to the field instance by (GD), so
        `M` passes (R) or is crossed only by Dead-Right — the tied class `hnT`). At a REGULAR End every
        name is an endable entry root (`Env.entryEndableRoot_regular_m409B`, from BC's `endable`), so
        `hdn` makes the dead-node case unreachable there: the KNF class is read only at the
        call-return End (relaxed `Env.EndableOrNoHard`, a `NoHard` caller root), where node-level
        DEAD-GOOD is false as a producer (m405I F4) and the case is m405I's (R)-level class (round 5
        RC-carry, not done). Verdict: **UNKNOWN**; the dead-node part TRUE-argued at the call-return
        End (m405I F6, not mechanized). Second new premise `hnB`: no `⊥` of the field's declared
        type at or structurally above the trigger (`Env.TrigBotAbove_m409B`, the forgotten-above
        class at a structural path: the dispatch takes a DEAD-RIGHT-F there,
        `Env.progress_trigBotAbove_m409B`, at either End). The other classes (BAD-HDR-HIDDEN, loan-spine
        DR, nested ⊥ / sites off a structural path, IDX, a trigger under a visible shared loan or
        reached through a loan, a trigger typed at a LIVE node) unchanged.
        **Round m426B (`reports/bc3-wB-m426.md`):** `hdn` narrowed further: a dead-node trigger
        whose BC view `&a mut (τ_p | w)` is forgettable (at the empty index, outside) is a
        DEAD-RIGHT-F at itself (`Env.progress_trigDeadForg_m426B`: Subtype-MutableBorrow-Dead-Right
        at the dead node of the field type, `Env.progress_forgStop_m404B` with `N = M`), so the
        row reads the dead-node class only at a non-endable entry root AND at a trigger that is
        not forgettable. That is the class m405I's RC-carry refutes (a failing trigger has a
        forgettable cover, which FORG-INV / DP-CH push down to `M`); the producer of the RC-carry
        at the call-return End (body carry, `End {γ}` run, walk) is not done.
        **Round m443A (`reports/bc3-wA-m443.md`): the callee half of that producer is done, in
        syntactic form.** The body's per-depth carry `Env.SynCarry_m372B` runs from depth `1` (the
        caller's own frame) and gives the sixth caller fact `Call.CallerMbSyn_m443A`: at the
        CallPtr's return state every mutable borrow of a named caller root whose `α₀` is neither
        live in `Γ` nor reached from it is off the folded spine or inside a fold hiding its chain
        (`Call.callPtr_newSubjOffSpine_m443A`), hence not pinnable
        (`Value.MbSynV_m443A.not_pinnable`), outside the destination's output. A trigger of this
        row (revealable, hence on the spine; off the hiding chains, `hch`) therefore reached its
        position during the `End {γ}` run — a landing or an unblocking at a landing site, whose
        cover DF′ (`ReorgEnd.G19LandAt_m391A`) gives — and the "(R) or cover" fact is that landing
        cover. Open: "pinnable ⇒ below a landing cover" along the End run, the closing drop and the
        walk, then the push-down to `M` (`Env.trigForg_of_structCover_m426B` /
        `…foldCover_m426B`, FORG-INV above the fold). Verdict unchanged: UNKNOWN, TRUE-argued at
        the call-return End.
        **Round m447A (`reports/bc3-wA-m447.md`): stage (E) is proved and its phase-start facts are
        a premise (through `hpp`).** `Env.ProgressPremises` carries `ReorgEnd.PinIfHard_m447A` (B8's
        new hypothesis, produced at Eval-CallPtr by `Call.callPtr_pinIfHard_m447A` from stage (S)
        and DF′), and `Env.ProgressPremises.pinExit_m447A` gives, at a non-endable entry root, the
        pinning invariant `Env.PinInv_m447A` at the End run's exit `Ω_f`: every mutable borrow of a
        relevant root whose `α₀` is hidden and unprotected in `kill(Γ, Α)` at the End's entry, at a
        pinnable position, has a forgettable ancestor-or-self in the phase context or lies below the
        destination's entry cover (all 26 rules and the batch, `DirectReorgEnd.pinInv_m447A`; a
        position becomes pinnable only by a landing, at a site DF′ covers). What the dead-node case
        still owes: the metadata End and the closing drop (the cover node's BC view ended, paths
        shortened), the walk (W: a W / AL / RAISE-DR step raises the headers of the folds strictly
        between its anchor and its leaf, `τs ≤ τs'`, and BC forgettability is not upward-closed, so a
        fold cover strictly inside the anchor is not kept by the step data), the destination region
        (its entry cover is the output's endable source, not a forgettable node), and the push-down
        (D′) to `M`. Verdict unchanged: UNKNOWN, TRUE-argued at the call-return End.
        **Round m451A (`reports/bc3-wA-m451.md`):** the metadata End and the closing drop keep the
        pinning invariant (`ReorgEnd.pinStart_m451A`: it holds at the walk's start, same context).
        The walk keeps `M`'s own forgettability unless a step CROSSES `M` (raises a fold header
        inside its content); at a crossing the step data do not keep it — kernel-checked
        counter-shape `Tests/M451AWalkCrossScratch.lean` (`kt_*`: a forgettable trigger, crossed by
        a raise `S<&'b mut (u32 | u32)> ↦ S<&'b mut (u32 | ⊥ u32)>` with the crossing fact holding,
        still fails (R) and is no longer forgettable). Reachability of that shape unknown. Verdict:
        UNKNOWN (the "TRUE-argued at the call-return End" reading rested on the walk keeping the
        cover, which is false as a step lemma).
        **Round m454A (`reports/bc3-wA-m454.md` cp. 3, fix (b), design):** the counter-shape loses
        `M`'s forgettability only at a crossing of `M` while `M` is a TRIGGER: (R) is kept forward by
        every walk step at a gated subject (a crossing by `Value.CrossTransfer` at `Γ^Ω`, a
        non-crossing step leaves the content or blocks `M`), so this row's trigger failed (R) at every
        earlier walk state. A site realized at a prefix of an OUTERMOST trigger
        (`Env.walkTrig_outermost_m454A`) crosses no trigger. With the dispatcher picking an outermost
        trigger, `M`'s cover at the walk's start reaches this row's use except through the site-free
        DRT branch and this row's own step; not wired (the dispatcher's selection, a step-level
        "crosses no trigger" fact and the walk carry of F_M / G_vis remain). Verdict: UNKNOWN.
        **Round m466B (`reports/bc3-wB-m466.md`): the order is wired, the cover is carried along the
        ORDERED steps, and the dead-node case is read only off the ordered walk.** (1) The dispatcher
        picks the OUTERMOST trigger on its path (`Env.walkTrig_outermost_m454A`); new premise `hout`.
        (2) The trigger cover `Env.TrigCov_m466B` (every current-frame pinnable mutable borrow with a
        hidden unprotected initial lifetime passes (R) or is covered: F_M, or a dead-good node at a
        visible prefix) holds at the walk's start (`ReorgEnd.walkStartTrig_m466B`) and is kept by every
        ORDERED step (`Env.OrdStep_m466B`: a walk step keeping the content view of every such borrow
        failing (R); `Env.TrigCov_m466B.ordStep`: a crossed borrow passing (R) keeps it by the step's
        gate, which selects every such borrow). B8 passes it at every ordered-reachable state; there
        the dead-node case is a DEAD-RIGHT-F (F_M, `Env.progress_trigDeadForg_m426B`) or refuted
        (G_vis, `Env.trigDeadNode_falseG_m466B`). So `hdn` gains the conjunct "the state is not
        reachable from the walk's start by ordered steps": the dead-node case reaches the row only
        after a step changed the content view of a trigger. The dispatcher's own site realizations
        and DEAD-RIGHT-F steps at a prefix of the (outermost) trigger cross only strict prefixes of it
        (argued ordered); the steps not covered are the site-free DRT and the RAISE-DR "somewhere in
        the binding", the ARB branch's RAISE-DR, and the rows' own arbitrary steps (m451A's KC shows a
        crossing can lose F_M; not shown reachable). Verdict: UNKNOWN, narrower.
        **Round m471B (`reports/bc3-wB-m471.md`): the dead-node case is gone; the row owes an ORDERED
        step; the tied Dead-Right test is restricted.** Every step the walk takes is ordered
        (`Env.OrdStep_m466B`, round m471B: a step keeping the trigger cover, whose subjects are now the
        IFR ones) — the site realizations and DEAD-RIGHT-F steps at a prefix of the outermost trigger
        cross no failing subject (`Env.crossSafeF_of_outermost_m471B`), the RAISE-DR test crosses no
        selected borrow, the ARB dispatch's steps run where every IFR subject passes (R) — so the cover
        holds at every walk state, and the dead-node case is dispatched (F_M: DEAD-RIGHT-F at the
        trigger; G_vis: refuted, `Env.trigDeadNode_falseG_m466B`). `hdn` is now `hndn : ¬ TrigDeadNode`.
        Two changes make the row owe MORE: (1) its conclusion is an ordered step; (2) `hnT` is
        `¬ Env.FoldDRTSafe_m471B` — the dispatch no longer takes a tied Dead-Right crossing whose path
        crosses a failing IFR subject without G_vis (such a DEAD-RIGHT-F may lose that subject's
        forgettability, m451A's KC), so the row is now also read where only such an unsafe crossing
        exists. Verdict: **UNKNOWN**; not known false at any reachable use (no crate has an unsafe
        tied crossing at a candidate state). -/
  | candidateT_m206C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
      {root : Value} {W : PathElems} (hb : Ω₁.bindings[i]? = some (.named x, root))
      (hcur : i < Ω₁.curFrame.bindings.length)
      {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
      (hr : EnvRead Ω₁ ⟨i, W⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
      (hα : α₀ ∈ Ω₁.hidden.toFinset \ Env.prot (Γ.endLifetimes Alpha) Ω₁)
      (hch : ¬ Ω₁.InsideFoldedHidingChain ⟨i, W⟩ α₀)
      (hin : Ω₁.InsideFoldedRevealable_m140D ⟨i, W⟩ α₀)
      (hkt : HasType D Δ ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt (some α₀)) ∅ w τ_p)
      (hnt : ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w τ_p)
      (hno : ∀ Q' Z, W = Q' ++ Z →
        ¬ Value.RealizableSiteRA_m135D D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q')
      (hnT : ¬ Env.FoldDRTSafe_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i root)
      (hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω₁)
      (hfv : Env.FksViewHidUnprot_m112D D Δ (Γ.endLifetimes Alpha) Ω₁)
      (hnR : ¬ Env.RaiseDRSomewhereT_m396B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ i root)
      (hndn : ¬ Env.TrigDeadNode_m409B D (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root W)
      (hnB : ¬ Env.TrigBotAbove_m409B D (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root W)
      (hout : ∀ W₁ Z₁, W = W₁ ++ Z₁ → Z₁ ≠ [] →
        ¬ Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W₁) :
      Env.ProgressOpen D (∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁)
  /- Round m402A (`reports/bc3-wA-m402.md`): the row `fksRRestOuter_m323I` (the rest of (R) in
     OUTER activated content, `Env.FksV2RRestOuterAct_m386B`; FALSE AT A USE at crate KOAB,
     `reports/bc3-wC-m383.md` cp. 4) is **deleted**: with V1's exemption-free `outer_mb_syn` at the
     walk's end the activated-content case is empty (`Env.fksRRestOuter_of_mbSyn_m386B`). -/
  /-- **ARB-CUR: progress at a failing current-frame ARB-direct subject where no AW step exists**
      (round m332A; `reports/bc3-wI-m323.md` A3 with `reports/bc3-wC-m327.md` C1–C4). At a
      reached walk state, a subject of the new `Done` clause `Env.FksV2RArbCur_m323I` fails: a
      hidden unprotected mutable borrow `M` at a non-visible, current-frame position directly in
      the content of an activated reserved borrow, off the folds hiding its chain, whose content
      is not typed at its promise in `Γ^Ω`; and NO AW step (AW, AWc since round m423B) leaves
      the state (`hnaw`). The row owes some walk step lowering the measure. The proved routes —
      (P) a Dead-Right crossing at or above `M` on a structural content path with (CF) at `M`
      (`Env.SimInvariantCore.arbRouteP_m332A`, m323I's constructor; TC3-ARB(a)) and (⊥) a `⊥`
      image at `M` (`Env.SimInvariantCore.arbRouteB_m332A`, m327C's constructor C1;
      TC3-ARB(a)-BOT) — produce AW steps, so they are excluded by `hnaw`. What reaches the row:
      N1 (CF fails at `M`: a hidden unprotected borrow crossed above it — m327C C2: wrap the
      OUTERMOST such crossing, whose image is dead, argued), N2 (`M` structurally related to a
      mutable-borrow image, argued EMPTY by BC's `endable`, m327C cp. 5), N3-header (an ADT
      header image, no crate), N4 (the content path crosses a loan node: m327C C4, the loan-spine
      twin `Ty.StructAtL` of `structPath_inv` with `of_node`'s loan spines, not ported).
      Verdict: **UNKNOWN, TRUE-argued** (m327C cp. 5–6: an activated W-DR exists in every case,
      i.e. `hnaw` is argued unsatisfiable); not known false; no crate reaches it.
      **Round m346B (`reports/bc3-wB-m346.md`): narrowed** by the premise `hres :
      Env.ArbCurResidue_m346B …` (`Cleanup/WalkArb346.lean`). C2 and C4 are PROVED
      (`Env.SimInvariantCore.arbCurStep_m346B`): the AW step is looked for at or above the
      OUTERMOST hidden-unprotected crossing `Y` of the content path (`Env.arbOutermost_m346B`, now
      `Env.arbOutermostC_m423B`: its position has (CF) when the activated node's has), along the LOAN-AWARE path (m301B's
      `Value.drInv_m301B`: boxes, borrows, tuples, constructors, fake mutable loans, hidden shared
      loans, live reservations, conditionals); a crossed borrow related only by Dead-Right, or `Y` /
      a stop node that is a mutable borrow with a `⊥` or Dead-Right image, gives the step
      (`Env.ExitWrapDRStepAct.of_arbLeaf_m346B`, now `Env.ExitWrapDRStepActC_m419I.of_arbLeaf`).
      The row is now read only at: (O) a crossed
      hidden-unprotected mutable borrow ABOVE the activated node, outside a fold hiding its chain;
      (H) a live reservation (hard initial lifetimes) crossed between the activated node and `Y`;
      (L) the lockstep reaching `Y` with an image without forgettability data (m327C's N2: a
      congruence at a dead lifetime; also a reflexive leaf, Subtype-ReservedBorrow-Right, a
      loan-Right rule); (S) the lockstep stopping above `Y` at a node that is not a mutable borrow
      with a `⊥` / Dead-Right image (an ADT header, N3-header; a visible shared loan; a loan escape;
      a `⊥` above a box / tuple / constructor). Exact goal unchanged (some walk step with
      `WalkLex`). Why (L) is not closed: an AW wrap needs the LLBCα forgettability of the wrapped
      borrow (`Forgettable.mutBorrow_of_bc`), i.e. BC `Forgettable false` of its view, which at a
      congruence leaf no invariant stores (it needs the content's forgettability: `AdtLftForgettable`
      / Forget-variance arguments for an ADT content); m327C's emptiness argument for N2 at `Y = M`
      uses BC's `Endable` at the End, which the walk's premises do not carry (and at the relaxed
      End of Eval-CallPtr-Body-Return holds only for the entry-endable roots), and for a crossing
      `Y ≠ M` it would give (R) at `Y`, not a wrap. Verdict: **UNKNOWN**; TRUE-argued only for (L)
      at `Y = M` at the regular End (m327C cp. 5); (O), (H), (S) not crated; not known false.
      **Round m423B (R-AWC, `reports/bc3-wI-m419.md` cp. 2–3, `reports/bc3-wC-m421.md`;
      `reports/bc3-wB-m423.md`): narrowed again.** The row was FALSE AT A USE at m419I's crate KH,
      case (H) (a live reservation `RL(true, ℓ7, 'a2, …, 'k3, …)` crossed between the activated
      node and the subject: AW's hard-free conjunct refused every wrap below it). The fourth step
      kind is now AWc (`Env.PostWalkStepAWc_m419I`: the hard-free conjunct in outer frames only,
      the semantic crossing fact `Env.CrossFactW_m419I` in place of (CF)); `hnaw` quantifies over
      AWc; the producers (`Env.ExitWrapDRStepActC_m419I.of_arbLeaf`, `.of_nodeCur`) ask no
      hard-free crossing, and a crossing ABOVE the activated node keeps its content's BC view
      (`Env.CrossFactW_m419I.of_arb_m423B`). (H) and (O) are DELETED from
      `Env.ArbCurResidue_m346B` / `Value.ArbStuck_m346B`. At KH the lockstep passes the
      reservation by `DrCongrL.resLoan` and reaches `M` with the Dead-Right image (m419I cp. 2), so
      an AWc step exists and the row is not read there. What reaches the row now: **(L)** the
      lockstep reaches the outermost hidden-unprotected crossing `Y` (no such crossing above it
      inside the content) with an image without the leaf data (`¬ Value.ArbLeafOk_m346B`: a
      congruence at a dead lifetime, m327C's N2; a loan image, m421C's crate LL — reachable, but an
      AWc step exists there); **(S)** the lockstep stops strictly above `Y` at a node that is not a
      mutable borrow with a `⊥` / Dead-Right image (an ADT header, a visible shared loan, a loan
      escape, a `⊥` above a box — m421C's crate SB, reachable, an AWc step exists there).
      Verdict: **UNKNOWN**; not known false (m421C: SB and LL are reachable but not false; its
      HDR-H candidate — an ARB in a fold field whose stored type names the fold's hidden
      existential — is a possible false-at-use shape for (L), not crated); (L) argued TRUE at the
      regular End with index `∅` by m419I's R-XF route (DEAD-GOOD, not ported).
      **Round m428B (R-ARB, `reports/bc3-wI-m422.md` cp. 3, `reports/bc3-wC-m425.md` C1–C5;
      `reports/bc3-wB-m428.md`): narrowed again** by `hnrd : ¬ ∃ Ω₂,
      Env.PostWalkStepRD_m385I …` (the reader `Env.postWalk_progressArb_m332A` takes a RAISE-DR
      step, the fifth disjunct, when one exists). The row was FALSE AT A USE at m422I's crates HG
      and HG2 and at m425C's crates HG-F and HG-N (an activated reserved borrow, BC-invisible inside
      a fold field or inside another activated borrow's content, whose STORED current still names
      a lifetime hidden afterwards; no AWc step there). RAISE-DR now passes activated reserved
      borrows (AR-RAISE: `Value.RaiseDR_m385I.arbLeaf` / `.arbStep`, the stored current raised and
      the content re-checked against the RAISED type), its Dead-Right leaf wraps any node holding an
      open borrow (DR-ARB, C1), and its anchor may be an activated reserved borrow keeping its
      stored types (AW-R, C2): at the walk states of HG, HG2, HG-F and HG-N a RAISE-DR step exists
      (kernel-checked, `Tests/M428BProdScratch.lean`: `M428BCrate.hg_rd_m428B`, `.hg2_rd_m428B`,
      `.hgf_rd_m428B`, `.hgn_rd_m428B`, through the constructors of
      `Cleanup/WalkArbRaise422.lean`; the LLBCα traces of the crates stay argued, m422I / m425C),
      so the row is not read there. What reaches the row now: (L) / (S) at a state with neither an
      AWc nor a RAISE-DR step. Not proved: the general producer (m425C's dispatch C5: descend the
      holding fold's field typing, or the outer activated borrow's stored typing, to the activated
      borrow; take the field's current (AR-RAISE) or its Dead-Right image (DR-ARB); rerun the
      lockstep against the raised target with R-XF's crossing facts; DG-3 at the wrapped node),
      IDX-H, CR, and (L) at a BC-visible activated borrow (R-XF). Verdict: **UNKNOWN**; not known
      false (no crate reaches it).
      **Round m431B (R-XF, `reports/bc3-wB-m431.md`; m419I cp. 4, m421C C5–C6, m422I cp. 3–4):
      narrowed again**: `hres` is now `Env.ArbCurResidueX_m431B` (`Cleanup/WalkArbXF431.lean`).
      The dispatch `Env.SimInvariantCore.arbCurStepX_m431B` runs the lockstep of the stored typing
      along the WHOLE content path to `M`, with the crossing facts of the hidden-unprotected
      borrows crossed above a wrap from DEAD-GOOD (`Env.ArbContentXF_m431B.of_lockstep`: anchor
      lemma + dead clause + empty filtered index), so an AWc step exists at a Dead-Right crossing,
      at a mutable-borrow stop with a `⊥` / Dead-Right image, or at `M` with such an image; a
      congruence image at `M` is refuted by DG-3 against `hnt`. The former residue (L) with a
      mutable-borrow image (m327C's N2, the heart of (L)) is GONE. What reaches the row: (CR) the
      binding is not an endable entry root (call-return End; no DEAD-GOOD); (HDR) the stored
      typing names a hidden lifetime, or (IDX) the index at the activated node does — both only at
      BC-INVISIBLE activated borrows (a BC-visible one's stored typing and index are BC-valid:
      `Env.arbVisible_noHdrIdx_m431B`); (STUCK) a loan image at `M` (L-LOAN) or a stop above `M`
      that is not a mutable borrow with a `⊥` / Dead-Right image ((S)). Verdict: **UNKNOWN**; not
      known false (m421C's SB / LL are reachable (STUCK) states where an AWc step exists — the
      producer is the ⊥-stop / loan-Right extension of the lockstep, not done; HDR at HG / HG2 /
      HG-F / HG-N is excluded by `hnrd`). Same round, later: the lockstep is EXTENDED through the
      loan-Right layers of the target (`Value.LockX_m431B`, `Value.drInvX_m431B`; m421C's C4 (ii):
      crate LL's loan image `⌊∅ mut X⌋` peels to the Dead-Right image `X`), so (STUCK) is a
      non-peelable image at `M` (Subtype-MutableLoan-RightForget) or a stop above `M` with a
      non-peelable image (a `⊥` above a box — crate SB —, an ADT header, a loan escape); and the
      **dispatch C5** (m425C) is PROVED from its data (`Cleanup/WalkArbC5431.lean`): at an
      activated borrow held at a visible path of a fold field or of an outer activated borrow's
      content, the container's typing followed to it by congruence or activation RAISES the stored
      current (AR-RAISE / AW-R) and the content is re-checked against the raised typing with DG-3
      at `M` (a region hidden by the holding fold makes `M` IFHC), or relates it by Dead-Right
      (DR-ARB): a RAISE-DR step (`Env.ArbC5FoldData_m431B.step`, `Env.ArbC5ArbData_m431B.step`).
      The row takes the negations `hc5f`, `hc5a` (discharged by the reader from `hnrd`). What
      reaches the row now: CR; HDR / IDX at a BC-invisible activated borrow WITHOUT C5 data (the
      container relates it by another rule — `⊥`, a loan layer, a non-raising image —, the raise's
      filtered index is not empty (IDX-H), the content's lockstep against the raised typing does
      not reach `M` with a leaf / an anchored congruence, `M`'s region is hidden by something other
      than the holding fold, a selected (hidden) borrow is crossed between the anchor and `M`, the
      fold has an anchor `ζ`, or the container is deeper than one level); (STUCK). Verdict:
      **UNKNOWN**; not known false (every crate reported — KH, SB, LL, HG, HG2, HG-F, HG-N — has a
      step: KH / LL by AWc through `arbCurStepX_m431B`, HG / HG2 / HG-F / HG-N by C5; SB is the
      ⊥-stop, an AWc step exists there, m421C cp. 3, but its producer is not proved).
      **Round m434B (`reports/bc3-wB-m434.md`): (STUCK) narrowed**: `hres` is now
      `Env.ArbCurResidueS_m434B` (`Cleanup/WalkArbStuck434.lean`; the reader calls
      `Env.SimInvariantCore.arbCurStepS_m434B`). The image at `M` (RightForget, shared Dead-Right)
      is wrapped by `W = &∅ mut (⊥τ_p | ⊥τ_p)` (`BC.SubtypeTF.wImage_m434B`: `M`'s view is
      anchored, so a congruence inside a RightForget premise has a dead region); a forget-shaped
      stop (`⊥` — m421C's ⊥-stop, crate SB —, Dead-Right, under loan-Right / RightForget layers) is
      closed by WRAP-MB in the activated content (`of_wrapMB_m434B`); an anchored mutable-borrow
      stop by `W`; and at CR / HDR / IDX the crossing-free route (`Env.arbCF_m434B`, no DEAD-GOOD
      needed when the content crosses no hidden-unprotected borrow above `M`). What reaches the row
      now: CR / HDR / IDX (without C5 data) with a hidden-unprotected crossing above `M` or a stuck
      crossing-free route (a congruence image at `M` — m421C's HDR-H shape —, a non-leaf image with
      a hidden lifetime in the stored typing, a stuck stop); (STUCK′) a
      stop strictly above `M` with no joint (the ADT-header stop and the source-side visible
      shared loan are followed by the lockstep since this round: `Value.JointR_m434B`), where the
      first anchored mutable borrow below the stop (`M` at the latest) is preceded by (RL) a reserved
      loan with a current (the focused activation `resLoanLeft` among others; WRAP-MB not
      applicable either), or (NF) a crossed borrow whose promise names a hidden lifetime — every
      other stop (forgettable: `Value.stopForg_m434B`) is closed by replacing that anchored borrow
      by `W` inside any typing and forgettability of the stop (`BC.SubtypeTF.replaceWF_m434B`). Verdict: **UNKNOWN**; not known false (every crate reported —
      KH, SB, LL, HG, HG2, HG-F, HG-N — has a step: KH / LL / SB by AWc through
      `arbCurStepS_m434B`, the HG family by C5).
      **Round m458B (`reports/bc3-wB-m458.md`; design `reports/bc3-wI-m452.md`,
      `reports/bc3-wC-m455.md`): (RL) narrowed.** The row was FALSE AT A USE at m452I's crate RLA
      and m455C's RLS-A′ / RLS-A″ (an `RL(true)` first below the stop, no dead wrap possible). AWc's
      leaf is now `Value.ActLeaf_m452I` (dead wrap, WRAP-V-RES `VML(ρ, ρ, u, τ_N, [])`, DEMOTE
      `RL(true) ↦ RL(false)`; the latter two in an activated reserved borrow's content only), and the
      stop handling `Env.arbStop_m434B` first runs the reservation routes `Env.arbRes_m458B`: a
      forget-shaped stop at or above the first reservation `C` (DEMOTE when `C`'s activation lifetime
      is dead, else WRAP-V-RES with `ρ` its own loan lifetime); at a stop AT `C`, a focused
      activation (DEMOTE when its filtered index is dead — RLA —, else WRAP-V-RES when the future
      is forgettable inside — RLS-A′) or a RightForget head (WRAP-V-RES with `ρ = α_t`, re-check
      Refl — RLS-A″). `Env.ArbStopStuck_m434B` carries the blocked routes
      (`Env.ArbRLStuck_m458B`): what is left of (RL) is a stop strictly above `C` that is not
      forget-shaped, or a stop AT `C` that is not forget-shaped whose X2 heads have a live filtered
      member and a non-forgettable future (argued unreachable, m455C task 3: the enclosing
      activation's guard makes the future forgettable) and whose RightForget heads have a lockstep
      index member outside `C`'s LLBCα index that is live in `kill α_t` (no crate). Regressions
      RLA, RLS-A′, RLS-A″ kernel-checked (`Tests/M458BRegScratch.lean`). Verdict: **UNKNOWN**; not
      known false. -/
  | arbCurStep_m323I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {π_b : Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
      (hr : EnvRead Ω₁ π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ Ω₁.VisiblePath π_b)
      (hα : α₀ ∈ Ω₁.hidden.toFinset \ Env.prot (Γ.endLifetimes Alpha) Ω₁)
      (hch : ¬ Ω₁.InsideFoldedHidingChain π_b α₀)
      (hcur : π_b.pos < Ω₁.curFrame.bindings.length) (harb : Ω₁.ArbDirectPath_m140D π_b)
      (hnt : ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w τ_p)
      (hres : Env.ArbCurResidueS_m434B D Δ Γ Alpha Ω₀ Ω₁ π_b)
      (hnaw : ¬ ∃ Ω₂, Env.PostWalkStepAWc_m419I D Δ (Γ.endLifetimes Alpha) Ω₁ Ω₂)
      (hnrd : ¬ ∃ Ω₂, Env.PostWalkStepRD_m385I D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂)
      (hc5f : ¬ Env.ArbC5FoldData_m431B D Δ Γ Alpha Ω₀ Ω₁ π_b ℓ α₀ α τ_p_0 τ_p w)
      (hc5a : ¬ Env.ArbC5ArbData_m431B D Δ Γ Alpha Ω₀ Ω₁ π_b ℓ α₀ α τ_p_0 τ_p w) :
      Env.ProgressOpen D (∃ Ω₂, Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁)
  /-- **R-LEAF-SHARED, current frame: (G) at the bad crossings of hidden initial lifetimes**
      (round m136D, `reports/m135D-part-D.md` D2, D4): as `leafSharedOuter_m135D` at a binding of
      the current frame. There (S) and (U) are trivial (`Env.WalkSpineOk.cur_m136D`,
      `Env.CrossedUnburied.cur_m136D`) and the walk gate selects hidden initial lifetimes only
      (`Env.WalkGate.cur_m136D`), so the row owes (G) only, for crossed mutable borrows whose
      initial lifetime is hidden and unprotected or hidden with an `∅` view, at the bad crossings
      (`Value.WalkCrossBad_m22w3`). Verdict: **UNKNOWN** — false as a bare proposition (argued: a
      VML leaf below a gated crossed borrow whose promise has a non-loan type there), excluded at
      use only in the good case; the bad crossings are the bad-header class shared with #13–#18
      and `deadRightUngated`. Round m139A: `ζ = none`.
      Round m141A (W3b of `reports/bc3-wD-m140.md`): `hsite` / `hout` replaced by `hst : Env.SiteOnTrigger_m140D …` — the
      realized site lies at a prefix of the path of a trigger subject of the binding
      (`Env.WalkTrigSubj_m140D`) and is the outermost realizable site there; the row only gains
      a premise (weaker), verdict unchanged.
      Round m386B (plan P1 of `reports/bc3-wI-m381.md`): the only R-LEAF-SHARED row —
      `Env.ProgressOpen.leafShared_m136D` takes the dispatch's `hcur`, and the outer row
      `leafSharedOuter_m206C` (vacuous at every use) is deleted. Statement and verdict unchanged:
      **UNKNOWN** (false as a bare proposition, argued; residue D3-cur of m381I cp. 4: a crossed
      hidden `Y` under a bad header; m383C cp. 3's RAISE-DR is argued to serve its crossed form).
      **Round m440B (G-IFHC, step 1 of `reports/bc3-wI-m429.md`'s plan): the selection is narrowed**
      — a hidden-unprotected `α₀` is selected only off the folds hiding its chain on the anchor's
      spine (`¬ Ω₁.InsideFoldedHidingChain ⟨i, Q ++ [.field 0]⟩ α₀`, `Env.WalkGate.curNH_m440B`).
      This removes m429I's candidate FALSE shape (an IFHC crossing whose live node and bad header
      come from a self-referential declaration). Verdict: **UNKNOWN**, TRUE-argued at the remaining
      (non-IFHC) crossings by VIS-DEAD (m429I cp. 4); no reachable read known.
      **Round m465A (step 4 of `reports/bc3-wI-m429.md`'s plan, `reports/bc3-wA-m465.md`): the
      conclusion is "(G) OR a walk step"** (`∨ ∃ Ω₂, Env.PostWalkStep … ∧ Env.WalkLex Ω₂ Ω₁`, m429I's
      `LeafSharedOwed`): where VIS-DEAD's visible node is Dead-Right-typed the crossing fact need not
      hold, but the OUT-DR step does. The readers return the step (`Env.ProgressOpen.leafShared_m136D`
      takes `¬ ∃ step`; its callers decide it first). Weaker row, same premises. Verdict:
      **UNKNOWN**, TRUE-argued (VIS-DEAD: a dead congruence node gives (G), a Dead-Right one the
      OUT-DR step); no reachable read known.
      **Round m471B (`reports/bc3-wB-m471.md`): the step disjunct is an ORDERED step**
      (`Env.OrdStep_m466B`, a step keeping the trigger cover), and its readers decide "no ordered step"
      first, so the row is read also where a walk step exists but none keeps the cover. Verdict:
      **UNKNOWN**, TRUE-argued (VIS-DEAD); no reachable read known. -/
  | leafSharedCur_m135D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
      {root out f' u nd : Value} {Q P : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
      (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
      (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P u) (hwP : Write vs[k] P nd f')
      (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out)
      (hst : Env.SiteOnTrigger_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i root
        (Q ++ .field k :: P))
      (hi : i < Ω₁.curFrame.bindings.length) :
      Env.ProgressOpen D
        (Value.WalkCrossBad_m22w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q)
          (fun α₀ α => (α₀ ∈ Ω₁.hidden.toFinset \ Env.prot (Γ.endLifetimes Alpha) Ω₁ ∧
              ¬ Ω₁.InsideFoldedHidingChain ⟨i, Q ++ [.field 0]⟩ α₀) ∨
            (α = none ∧ α₀ ∈ Ω₁.hidden)) T n αs τs ηs none k vs[k] f' P ∨
          ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
            (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁)
  /-- **R-REALIZE-RF-FOLD: the step-local facts of a VML realizing a RightForget site in a field
      of a fold anchor** (round m10, w3; the narrowing of `realizeRF` when the binding is named,
      the site's typing anchor is the field `k` of the folded value at `Q`, and the node `N` is
      not itself a ⊥ or a VML): the leaf `N ↦ VML(ρ, ρ, N, τ_N, [])` at the site path `Q₁`
      (round m16: `τ_N` the site's killed type `σ`; was `toBC N`, whose view's re-check needs
      `toBC N ≤ τ'` unkilled, FALSE in general; on the derivation route `Value.RfRoute_m16w3`
      the case is `realizeRFRoute`, here `hoff`).
      Owed, the premises of `Env.PostWalkStepW.of_vml_m10w3` not given by the site or by the
      walk's invariant (`Env.SimInvariantCore.anchorFacts_m10w3`), when `Q₁` is a loan spine of
      the field (otherwise the site lies below a nested fold, an activated node or a VML and is
      not realizable: round m136D, `Value.RealizableSiteRA_m135D`): the anchor well formed after, the
      field type's walk reaching `mut_loan ρ` at `Q₁` for every declaration (the site gives it
      at the anchor's typing, `Value.SiteRF`'s `StructAtD`/`SubtypeTF`) (round m11: the
      value-level forgettability of `N` is proved from the site's BC `Forgettable(true, toBC N)`,
      `Env.SimInvariantCore.forgettableAt_m11w3`; the gate, spine and unburied facts are
      `leafShared`'s), the gate's
      crossing fact, the leaf condition (`ρ` frozen, or hidden by an enclosing fold: R-HRF), the
      spine's frozen-or-hidden hard lifetimes and the unburied crossed borrows. Round m16: owed
      also the killed typing `toBC N ≤ τ_N` at `N`'s LLBCα index and `τ_N`'s validity. Verdict:
      **TRUE-argued** for the leaf condition (as `realizeRF`); **UNKNOWN** off the route for the
      index of the killed typing and the re-check (the site's `ΑQ` is existential), FALSE in
      general below a nested Dead-Right crossing (#16). Round m139A: the fold anchor is `ζ = none`
      (a theorem, `Env.HiddenWf.foldAnchor_none_m139A`; `hoff` therefore excludes only the
      structural / field-type / killed-typing parts of the route), and the leaf condition is the
      guarded one (outer frames only, `ρ` frozen or hidden, as `realizeRFRoute`): the old
      `InsideFoldedHiding` conjunct was false at a current-frame anchor with a live local `ρ`.
      Verdict: **UNKNOWN** (the re-check / index part; the nested Dead-Right part false as a bare
      proposition, UNKNOWN at use: the dispatch rewrites a Dead-Right crossing on a structural
      site path first).
      Round m141A (W3b of `reports/bc3-wD-m140.md`): new premise `hst : Env.SiteOnTrigger_m140D …` — the
      realized site lies at a prefix of the path of a trigger subject of the binding
      (`Env.WalkTrigSubj_m140D`) and is the outermost realizable site there; the row only gains
      a premise (weaker), verdict unchanged.
      **Round m157A (W6 of `reports/bc3-wD-m138.md`): restated on the anchor's own field typing,
      existentially.** The site's witnesses (`σ`, `ρ`, `ΑQ` of `hs`) no longer fix the
      realization: the row owes SOME VML `VML(ρ', ρ', N, τ_N, [])` at `Q₁` (`f'` its write) with
      `ρ'` live, the field type's walk reaching `mut_loan ρ'` at `Q₁`, the killed typing of `N`
      at its LLBCα index, `τ_N` valid, the VML well formed, the re-check of the rewritten field
      against its declared type (the anchor's own derivation), and the guarded leaf condition at
      `ρ'`. The former conclusions at the site's `ρ` and at an arbitrary `τ_N` were false bare
      (`reports/m135D-part-B.md`: a site allows `ρ' ≥ ρ`; an adversarial `σ` is invalid). The
      former conjunct "the rewritten fold is well formed" is now PROVED in the dispatch
      (`Env.SimInvariantCore.foldWfAfter_m12w3` from the VML's LLBCα leaf, its well-formedness and
      the re-check). Verdict: **UNKNOWN** — the re-check off the route is the class of
      `actRecheckEsc` (loan path, type-level layers above the node; FALSE in general below a
      nested Dead-Right crossing, UNKNOWN at use: the dispatch rewrites a Dead-Right crossing on
      a structural site path first).
      **Round m239B (repair of crate KDRN, `reports/bc3-wI-m236.md` cp. 4): new premise `hnT : ¬
      Env.FoldDeadRightSomewhereT_m239B …`** — no fold of the binding has, along a structural path
      of one of its fields, a Dead-Right crossing at ANY level of the field's typing (tied to the
      derivation: `BC.SubtypeTF.DeadRightAlongT_m239B`). The dispatch tests it first and takes
      DEAD-RIGHT-F when it holds (`Env.progress_foldDRT_m239B`, a theorem; the nested level by
      `Env.FoldDeadRightAt.of_deadRightAlongT_m239B`). Before: **FALSE AT ITS USE at crate KDRN**
      (m236I: a RightForget site below a Dead-Right crossing one Subtype-Cons-Adt below the outer
      level of the field's typing, `W-cons [A]` against `W<&∅ mut (…)>`; the old test `hDR` only read
      the outer level, the re-check of the rewritten field then fails for every realization). At
      KDRN now: the crossing at `[field 0]` is a tied level (Subtype-Cons-Adt is a congruence on the
      fields, its rebuild is the level's), so `hnT` is false there and the row is not read; the
      dispatch takes DEAD-RIGHT-F at `A`, a GATED step (no mutable borrow is crossed above the
      written node: the gate `Env.DrStepGated_m20w3` is vacuous), so no row at all is read at KDRN.
      Verdict: **UNKNOWN** — the re-check off the route and the index of the killed typing; the
      Dead-Right part along structural paths is excluded at every level and every fold. Not
      excluded (open, not crated): a crossing below a value-level loan node of the field (the test
      asks `StructAlong`), the forgettability-transfer escapes (RightForget / Bot layers), a
      conditional. Not known false at any reachable use.
      **Round m289A (`reports/bc3-wC-m286.md` cp. 3, EL-2): conclusion STRENGTHENED** — the leaf
      condition's hidden disjunct carries the enclosing-fold witness on the leaf path,
      `ρ' ∈ Ω₁.hidden ∧ root.InsideFoldedHidingChainAlong Ω₁ (Q ++ .field k :: Q₁) ρ'` (the step's
      new conjunct `Env.WalkLeafEncl_m286C`; the chain form of R-HRF, which this row's verdict
      already argued for a hidden `ρ'`). Verdict of the added part: TRUE-argued through
      congruences (m286C cp. 4), UNKNOWN through a Dead-Right typing inside a nested header
      argument (m286C TOP 2, the blind spot of `Env.FoldDeadRightSomewhereT_m239B`).
      **Round m386B (plan P1 of `reports/bc3-wI-m381.md`): new premise `hcur`** (the dispatch
      reads the row only at a current-frame binding, round m364A), and the guarded leaf-condition
      conjunct (`curLen ≤ i → ρ' frozen ∨ (ρ' hidden ∧ an enclosing fold hides it)`, vacuous at
      `hcur`) is dropped from the conclusion; the round-m289A strengthening is gone with it. The
      row only narrows. Verdict: **UNKNOWN** — the re-check off the route and the index of the
      killed typing (m381I cp. 4: route RF-DESC, the field's own descent along `Q₁`, with the
      bridge B-ST); not known false at any reachable use.
      **Round m404B (RF-DESC with B-ST, `reports/bc3-wB-m404.md`): new premise `hres`, the row is
      read only at the residue `RfDescRes_m404B`.** The dispatch runs the field's own descent to
      the site's node (`wdesc_m404B`, carrying the `StructAtD` image: B-ST) and realizes the site
      itself when the node's typing reaches, through target-side loan peels, a mutable-loan layer
      at a live lifetime whose image is exact (`RfLeafX_m404B`: the self-typed
      `VML(ρ, ρ, N, toBC N, [])`, killed typing by Refl — no index gap —, re-check by the descent's
      rebuild); a forgetting stop above with a mutable borrow below is DEAD-RIGHT-F (ESC-WRAP,
      `Env.progress_forgStop_m404B`); a RightForget stop above with an exact image is refuted by the
      site's outermost clause (`Env.SiteOnTrigger_m140D.noRfAbove_m404B`). Owed now only (a) when
      the node's own typing reaches no such layer with an exact image (B-ST loses the image only
      across a live reservation, at a node holding one, or at a reserved-loan type's future layer,
      `RfLeaf_m404B.exact_m404B`; otherwise the site's typing — an independent `StructAtD`
      image — is not the field's), or (b) at an ESC-WRAP residue stop above. Verdict:
      **UNKNOWN** at (a)/(b); not known false at any reachable use.
      **Round m438B (`reports/bc3-wB-m438.md`): `hres : RfDescRes_m438B`.** DEAD-RIGHT-F at a
      forgetting stop above the node is searched in every transparent direction
      (`Env.progress_forgStopG_m438B`); (b) is read at `ArlEscRes_m438B`; at a forgetting stop
      whose transparent path reaches the RightForget node with no such mutable borrow, the
      dispatch builds the self-typed `VML(ρ', ρ', N, toBC N, [])` at any live mutable-loan image
      `mut_loan(ρ', τ')` of the field type at the node when the stop's forgettability reaches the
      node inside an indirection (`Env.SimInvariantCore.rfSiteVml_m438B`); (c) is read only when
      it does not (`RfSiteRes_m438B`: the stop's forgettability reaches the node only outside,
      or no live mutable-loan image exists — at the site's own typing, only when its image peels
      to a reserved-loan type or `mut_loan(ρ, σ)` is forgettable outside,
      `Value.StructAtD.noSiteMut_m438B`). Verdict: **UNKNOWN** at (a)–(c); not known false at
      any reachable use.
      **Round m469B (R4d, `reports/bc3-wB-m469.md`): `hres : RfDescRes_m469B`.** The field's own
      descent keeps the image across crossed live reservations (`wdescX_m469B`): an exposed
      Subtype-ReservedLoan-Left crossing above the node (reached or stopped at) is an activation
      site strictly above the RightForget site, refuted by its outermost clause
      (`Env.SiteOnTrigger_m140D.noActAbove_m469B`); a crossing by Refl / congruence leaves a reserved
      type in the image. So (a) is read only with an intact image and no live reservation above
      the node; (b) only at ESC-WRAP's (iii-C) (`ArlEscC_m469B`: (iii-H) and RightForget strictly
      above are gone, `ArlEscX_m469B.splitStop_m469B`); (c) unchanged; (d) a reserved-loan or
      reserved-borrow type in the declared field type's image at a node of the path
      (`Value.ResTyImg_m469B`, exotic). Verdict: **UNKNOWN** at (a)–(c); not known false at any
      reachable use.
      **Round m471B (`reports/bc3-wB-m471.md`): `hnT` is `¬ Env.FoldDRTSafe_m471B`** (the dispatch takes
      a tied Dead-Right crossing only at a safe location, one crossing no failing IFR subject without
      a dead-good node at a visible prefix); the row is read also where only an unsafe one exists.
      Verdict unchanged: **UNKNOWN**. -/
  | realizeRFFold {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
      {root N : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
      {τ : BC.Ty} {ρ : Lifetime} (hb : Ω₁.bindings[i]? = some (.named x, root))
      (hQ : root.FoldedSpineAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
      (hs : ∃ (σ τQ : BC.Ty) (ΑQ : BC.LftSet),
        Value.StructAtD D true vs[k] τ Q₁ τQ ∧ Read vs[k] Q₁ N ∧
        BC.LftLive (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ρ ∧
        BC.Subtype D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt (some ρ)) ΑQ N.toBC σ ∧
        BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ΑQ true N.toBC ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ΑQ
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) τQ)
      (hP : vs[k].LoanSpineAlong false Q₁)
      (hoff : ¬ Value.RfRoute_m16w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k] none Q₁ T n αs τs ηs k ρ
        N)
      (hst : Env.SiteOnTrigger_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i root (Q ++ .field k :: Q₁))
      (hnT : ¬ Env.FoldDRTSafe_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i root)
      (hcur : i < Ω₁.curFrame.bindings.length)
      (hres : ∃ (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
        (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        RfDescRes_m469B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) vs[k] Q₁
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q)
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] N) :
      Env.ProgressOpen D (∃ (ρ' : Lifetime) (τ_N : BC.Ty) (f' : Value),
        Write vs[k] Q₁ (.virtualMutLoan ρ' ρ' N τ_N []) f' ∧
        BC.LftLive (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ρ' ∧
        (∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            ∃ τ', Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
              Q₁ (.mutLoan (some (.free ρ')) τ')) ∧
        BC.Subtype D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt (some ρ'))
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
            (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k] Q₁)
          N.toBC τ_N ∧
        τ_N.ValidLifetimes (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∧
        (Value.virtualMutLoan ρ' ρ' N τ_N []).WellFormed D Δ
          (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
            (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k] Q₁) ∧
        (∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Subtype D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt none)
              (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) f'.toBC
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k]))
  /-- **ARL-DESCENT: the descent state of the fold's own field re-check at an off-route
      activation site** (round m141A, W4c of `reports/bc3-wD-m140.md` §2.6; replaces the row
      `arlIndex_m135D`, which asked the activation guard at the reservation's VALUE index and was
      documented FALSE as stated at the reachable shape SACT, levels 1 and 2 — the conclusion's
      full negative kernel-checked at the instances, `reports/m140D-part-B.md`; the trigger-driven
      dispatch did not rescue it). In the field `k` of a fold anchor (`ζ = none`), at an
      activation site (`Value.SiteAct`, a live `RL(true)` at the loan-spine path `Q₁`) off the
      route `Value.ArlRoute_m14w3`, on a trigger's path (`hst`). Owed: the descent state
      `Env.ArlDescent_m140D` — SOME index `Αn` (the fold derivation's own index at the node), a
      guard `v_c.toBC ≤ e` at `filterLe(α, Αn)` with `&∅ mut(τ_p | e)` forgettable, the members
      of `Αn` dead or valid, and the rebuild of the field re-check for any node whose view is
      below every target of the activated view at `Αn`. From it the dispatch builds an ARL-LIFT
      step (`Env.progress_arlLift_m140D`: the non-dead members of `Αn` materialized as fresh
      visible shared loans around the ARL wrap, `Env.PostWalkStepAL_m140D`), no guard at the
      value index and no `actRecheckEsc`. Verdict: **UNKNOWN; TRUE-argued** when the fold's own
      derivation types the reservation by Subtype-ReservedLoan(-Left) + Activate below right
      rules and value-level loan congruences (then `Αn` is the derivation's index at the node and
      the rebuild is the derivation's context, as the realization pass's descent state
      `Env.ResStateB_m102D`; true at R-ACT / O1ACT / SACT by construction, the ARL-LIFT side
      kernel-checked at the SACT instances); UNKNOWN at the escape classes (the target keeps the
      reserved-loan type, a forgettability rule types the reservation, a nested Dead-Right
      crossing). Not known false at any reachable use. Proving it is the port of the pass's
      descent (600–1000 lines), a separate item.
      Round m157A: also read, through its rebuild clause only, by the de-reservation's re-check
      off the route (`Env.ProgressOpen.deresRecheck_m157A`: a loan-path site or an escaping
      inversion; the de-reservation's view is below every target of the activated view,
      `deres_recheckH_m14w3`). Same premises (an activation site off `Value.ArlRoute_m14w3`), same
      derivations; verdict unchanged.
      **Round m239B: new premise `hnT : ¬ Env.FoldDeadRightSomewhereT_m239B …`** (the dispatch's
      test, repair of crates KRF / KDRN of `reports/bc3-wI-m236.md`; not crated for this row: it
      needs a live reservation below a nested crossing — same mechanism, same repair). The nested
      Dead-Right escape class of the verdict is gone along structural paths of every fold. Verdict:
      **UNKNOWN; TRUE-argued** on the main derivations (unchanged); not known false at any
      reachable use.
      **Round m329A: the port is done; the row is narrowed to the descent's stops.** The descent
      of the field's own trans-free typing along `Q₁` (`arlDesc_m329A`,
      `Cleanup/ArlDescent329.lean`: every congruence, Refl above the node, SharedLoan-Subsumed,
      the Dead-Left rules, the target-side right layers and RightForget at `∅` are followed, a
      hidden shared loan is transparent, the contents of crossed live reservations are entered)
      proves the descent state whenever it reaches the reservation's Subtype-ReservedLoan-Left
      (`Env.ProgressOpen.arlDescent_m329A`; the members of `Αn` are dead or valid trivially,
      `lftDead_or_valid_m329A`). The row is now read only with `hesc : ArlEsc_m329A …`: the descent
      stops at a node of the path, TIED to the derivation (the node's typing and the rebuild of the
      field from any replacement below it), at (i) a forgetting rule (Subtype-Bot,
      Subtype-MutableBorrow/SharedBorrow-Dead-Right, Subtype-MutableLoan-RightForget at a non-empty
      lifetime), (ii) at the reservation itself, a reserved-loan target (Subtype-Refl or
      Subtype-ReservedLoan: the field type keeps `res_loan(α', …)` there — reachable only through a
      type argument of the fold instantiated by a reserved-loan type, BC's `Ty.WellFormed` does not
      exclude it; ARL-LIFT's view `res_loan(∅, …)` is below it only if `α'` is dead, and the
      derivation gives no guard at its index). Verdict: **UNKNOWN** at (i)–(ii) (the escape
      classes of round m141A's verdict, now exactly); not known false at any reachable use; no
      crate reaches them.
      **Round m386B (plans P1–P2 of `reports/bc3-wI-m381.md`, with `reports/bc3-wC-m383.md`
      cp. 6): the former row `actRecheckEsc` is MERGED into this one.** (1) New premise `hcur`
      (current-frame binding, as at every read of the RA dispatch since round m364A). (2) The
      premise `hoff` (off `Value.ArlRoute_m14w3`) is dropped: the row is now also read ON the
      route, where the structural re-check inversion (`Value.WellFormed.resRecheckR_m163B`) escapes
      — the two former reads of `actRecheckEsc` in `Env.ProgressOpen.actRecheck_m14w3` now go
      through the descent (`Env.ProgressOpen.arlDescent_m329A`), whose rebuild re-checks ANY node
      below every target of the activated view (m381I's `recheckH_or_esc_m381I`); the descent's
      stops are exactly this row's `hesc`. (3) The conclusion is the descent state OR a walk step
      lowering `Env.WalkLex` (m383C cp. 6: a forgetting stop — Bot / Dead-Right / RightForget —
      need not admit a descent state, but ESC-WRAP gives a step there; the readers return the
      step). Weaker conclusion, more premises dropped than added: the row is read at more states
      (the on-route escapes), each of which was a read of `actRecheckEsc` before, whose owed
      re-check the descent state implies. Verdict: **UNKNOWN** at the stops (i)–(ii); route
      ESC-WRAP (m381I cp. 4) with B-ST; (ii) TRUE-argued closable inside ESC-WRAP (m383C cp. 5,
      (3a)); not known false at any reachable use.
      **Round m404B (ESC-WRAP, `reports/bc3-wB-m404.md`): narrowed to `ArlEscRes_m404B`.**
      (1) Subtype-MutableLoan-RightForget at a DEAD lifetime is no stop any more (peeled: `kill` of a
      dead lifetime is the context, `BC.LftCtx.kill_eq_of_dead`). (2) A forgetting stop (Subtype-Bot,
      a Dead-Right rule) with a mutable borrow `Y` below the stop node along a
      forgettability-transparent path (`Value.FSpine_m404B`: boxes, tuples, constructed fields, fake
      and shared loans, conditionals) on a hard-free written path is a DEAD-RIGHT-F step
      (`Env.FoldDeadRightAt.of_forgStop_m404B`: `Y ↦ DMB(∅, c, c, c, c, some Y)`, re-typed by the
      stop's own rule, field re-checked by the stop's rebuild), gated or row `deadRightUngated`
      (`Env.ProgressOpen.arlDescent_m329A`). The row is read only at the residue: (i)
      RightForget at a live lifetime, (ii) a reserved-loan target at the reservation, (iii) a
      forgetting stop with no such borrow (the path from the stop node meets a live reservation's
      content first — the activation site's own included —, or the written path crosses a live
      reservation). Verdict: **UNKNOWN** at (i)–(iii); not known false at any reachable use. (i)
      and (ii) need the site's `StructAtD` image aligned with the descent's target, which
      `StructAtD`'s freedom (`vLoan` keeps type-level loan layers; `ite` / `vIte`) does not give;
      (iii) needs the forgettability of the reservation's realization at the stop's index
      (`inside = false`: index-sensitive) or a crossing of reservation content.
      **Round m438B (`reports/bc3-wB-m438.md`): narrowed to `ArlEscRes_m438B`.** (1) A forgetting
      stop whose forgettability-transparent path reaches the site's OWN reservation is an ARL-LIFT
      step (`Env.progress_forgSite_m438B`): the reservation is forgettable below the stop at some
      `(Α', ins')`; inside an indirection the ARL-LIFT node built from the site's own activation
      typing (`Value.SiteAct`, its index materialized as wraps) is forgettable at any index;
      outside one the reservation's `β` is dead, hence its `α`, and the content's kill-step form is
      a guard at the empty index; the stop's rule then re-types the rewritten node and its rebuild
      re-checks the field. (2) DEAD-RIGHT-F at a forgetting stop is searched in EVERY transparent
      direction below the stop, not only towards the site (`Value.ForgMB_m438B`,
      `Env.progress_forgStopG_m438B`). Read now only at (i) RightForget at a live lifetime, at the
      reservation or strictly above it without an exact image; (ii) a reserved-loan target at the
      reservation; (iii) a forgetting stop with no hard-free transparent mutable borrow below it in
      any direction, whose transparent path towards the site ends (iii-C) at a crossed live
      reservation before any mutable borrow, or (iii-H) at a mutable borrow below a crossed live
      reservation (P37). Verdict: **UNKNOWN** at (i)–(iii); not known false at any reachable use.
      (i) at the reservation and (ii) meet the index gap between the descent's index `A₁` and the
      site's guard index `ΑQ` (the ARL-LIFT wraps for `ΑQ` must be subsumed at `A₁`), which only a
      dead `α` removes; m383C's (3a) "index-free" claim does not hold for ARL-LIFT (the wraps) nor
      for the de-reservation (its guard at `filterLe α ΑQ = ∅`). The m434B tools (WRAP-MB,
      `replaceWF`) need a mutable borrow as the first MB-or-RL below the stop: (iii-C) is exactly
      their open (RL) shape.
      **Round m469B (R4d, `reports/bc3-wB-m469.md`): narrowed to `ArlEscRes_m469B`.** The descent
      keeps the declared field type's image across crossed live reservations (`wdescX_m469B`,
      `Cleanup/WalkDescX469.lean`): below a crossing by Subtype-ReservedLoan-Left the crossing is
      exposed (`WDCross_m469B`) and is an activation site strictly above the site, refuted by the
      outermost clause (`Env.SiteOnTrigger_m140D.noActAbove_m469B`); below a crossing by Refl or
      Subtype-ReservedLoan congruence (or a Subtype-ReservedLoan-Right peel at a holder) the image
      is a reserved type. So (iii-H) is gone (with no live reservation above the stop, the written
      path of a mutable borrow below it is hard-free, `Value.hardFree_m469B`), and so are (i)
      strictly above the reservation (exact image, refuted by `noRfAbove_m404B`) and (ii) (the
      reserved-loan target is a reserved type in the image), except through a reserved-loan or
      reserved-borrow type in the declared field type's image at a node of the path
      (`Value.ResTyImg_m469B`). Read now only at (i) at the reservation (`ArlEscAt_m469B`, intact
      image, no live reservation above), (iii-C) (`ArlEscC_m469B`), or that reserved type. Verdict:
      **UNKNOWN** at (i)-at / (iii-C); the reserved-type class is exotic (a fold instantiated at a
      reserved type); not known false at any reachable use.
      **Round m471B (`reports/bc3-wB-m471.md`): the step disjunct is an ORDERED step and `hnT` is
      `¬ Env.FoldDRTSafe_m471B`** (as `realizeRFFold`). Verdict unchanged: **UNKNOWN**. -/
  | arlDescent_m140D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
      {root : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
      {τ : BC.Ty} (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
      (hs : Value.SiteAct D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) vs[k] τ Q₁)
      {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
      {vis : Bool} {τs_l : List BC.Ty}
      (hrc : Read vs[k] Q₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
      (hP : vs[k].LoanSpineAlong false Q₁)
      (hst : Env.SiteOnTrigger_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i root
        (Q ++ .field k :: Q₁))
      (hnT : ¬ Env.FoldDRTSafe_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i root)
      (hcur : i < Ω₁.curFrame.bindings.length)
      (hesc : ∃ (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
        (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        ArlEscRes_m469B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) vs[k] Q₁
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q)
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
      Env.ProgressOpen D (Env.ArlDescent_m140D D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q Q₁
          T n αs τs vs ηs k hk α β τ_p v_c (latestFuture τ_f τs_l) ∨
        ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁)
  /-- **R-DR-UNGATED: a DEAD-RIGHT-F the walk needs but may not take** (round m20, w3; option (A)
      of `reports/bc3-inv-drcross-m18.md` §3, replacing the walk's crossing residue
      `Env.WalkOpen.deadRightCross`): the dispatch of `Env.progress_deadRight_m15w3` found the
      outermost pending RightForget or activation site below a Dead-Right crossing, and the
      DEAD-RIGHT-F step at the crossing (`hfd`) is not gated (`hng`: some gated mutable borrow
      crossed above it is not in the good case, `Value.DrCrossGood_m19w3` — typically a bad BC
      header, where the rewrite breaks its stored content typing, kernel-checked in
      `reports/bc3-inv-drcross-m18.md` §1). Owed: some walk step lowering the measure. Verdict:
      **UNKNOWN** — the walk has no other step realizing a site below a Dead-Right crossing (the
      re-check through the crossing is FALSE in general, #16); `reports/bc3-w3-m20.md` §2 builds
      a BC-accepted crate with the bad-header configuration in an arrived outer fold, but its
      gated borrow is reached by this dispatch only if a pending site lies below the crossing,
      which was not constructed.
      Round m141A (W3b of `reports/bc3-wD-m140.md`): new premise `hst : Env.SiteOnTrigger_m140D …` — the
      realized site lies at a prefix of the path of a trigger subject of the binding
      (`Env.WalkTrigSubj_m140D`) and is the outermost realizable site there; the row only gains
      a premise (weaker), verdict unchanged.
      Round m239B: also read by the dispatch's new first branch (`Env.progress_foldDRT_m239B`: a
      tied Dead-Right crossing at any level of a field of ANY fold of the binding, not necessarily
      above the site). Statement unchanged. At crates KRF / KDRN of `reports/bc3-wI-m236.md` the
      step is gated (no mutable borrow crossed above the written node) and this row is not read.
      Verdict unchanged: **UNKNOWN**.
      Round m294A (END-KS): the gate `Env.DrStepGated_m20w3` now also selects the crossed MEMBERS
      at an outer anchor (`Env.DrMemberSel_m294A`: initial lifetime or view a member lifetime,
      the subjects of the End kit's kill-step half, carried along the walk by
      `Env.SimKitKS.postWalk_m294A`). Statement text unchanged; the premise `hng` is weaker, so
      the row now also owes progress when the DEAD-RIGHT-F at the crossing is gated on
      `Env.WalkGate` but crosses, at an anchor not deep below a `⊥`, a member not in the good
      case. That configuration is argued not to arise at a producer-taken step
      (`reports/bc3-wC-m202.md` cp. 3 [A]: a member crossed by a DEAD-RIGHT-F lies below a landing
      slot on the folded spine, so the anchor is buried); not crated. Verdict unchanged:
      **UNKNOWN**.
      Round m302A (RET-KS V2, R3): `Env.DrMemberSel_m294A` is widened once more, to the borrows
      at an outer anchor whose initial lifetime is hidden and frozen-reached
      (`α₀ ∈ Ω.hidden ∧ α₀ ∈ Env.frz Γ Ω`: the reach-tracked subjects of a callee body, whose
      kill-step forms the walk carries for the caller, `Env.RFormsG_m297A.postWalkFrz_m302A`).
      Statement text unchanged; the premise `hng` is weaker again: the row now also owes progress
      when the DEAD-RIGHT-F at the crossing is gated on `Env.WalkGate` but crosses, at an outer
      anchor not deep below a `⊥`, such a borrow not in the good case. Same class as round
      m294A's widening (a gated DRG crossing a selected borrow in a bad case at an unburied
      anchor); m202C's [A] argument (a borrow crossed by a DEAD-RIGHT-F lies below a landing slot
      on the folded spine, so the anchor is buried) does not depend on the selection. Not crated.
      Verdict unchanged: **UNKNOWN**.
      **Round m386B (plans P1, P4 of `reports/bc3-wI-m381.md`; `reports/bc3-wC-m383.md` cp. 2):
      the site-free form.** (1) New premise `hcur` (current-frame binding: the outer half was
      vacuous already, `Env.deadRightUngated_outer_vacuous_m353I`). (2) `hst :
      Env.SiteOnTrigger_m140D …` is replaced by a bare trigger subject of the binding, `htrig :
      Env.WalkTrigSubj_m140D … i W` (which `hst` implies): the dispatch's NO-SITE branch
      (`Env.postWalk_progress_m7w3`, the KDR repair) now also tests
      `Env.FoldDeadRightSomewhereT_m239B` and takes DEAD-RIGHT-F through
      `Env.progress_foldDRT_m239B`, where no realizable site exists. So the row is owed at more
      states: an ungated DEAD-RIGHT-F at a current-frame binding with a trigger subject, with or
      without a realizable site on the trigger's path (at KDR itself the step is gated, the gate
      vacuous at `P = []`, and the row is not read). At the current frame the gate selects hidden
      unprotected / hidden-`∅` crossed borrows only (`Env.WalkGate.cur_m136D`; `DrMemberSel` is
      outer-only). Verdict: **UNKNOWN** — residue D3-cur (m381I cp. 4: a crossed hidden `Y` under a
      bad header above the first Dead-Right crossing; m383C cp. 3's RAISE-DR is argued to serve
      it); not known false at any reachable use.
      **Round m391A (R-G, G-SEM of `reports/bc3-wI-m390.md` cp. 3).** Before this round the row was
      FALSE AT A USE at crate KD3X-N (m390I cp. 2): the syntactic gate failed at the decomposition
      of the write through a nested FOLDED value (`StructAlong` stops at a fold) although the
      step is sound. The gate's conclusion is now the crossing fact itself (`HasType … w' τ_p`),
      so `hng` is read only at a genuine crossing failure; at KD3X-N the gate holds and the row is
      not read. Statement text unchanged. Verdict: **UNKNOWN** (as above).
      **Round m440B (route OUT-DR of `reports/bc3-wI-m429.md`, `reports/bc3-wB-m440.md`): new
      premise `hres : Env.OutDRRes_m440B …`, the row is read only at its residue.** With G-IFHC
      (`Env.WalkGate` selects no FKS subject inside a fold hiding its chain) and G-LS (the gate's
      decompositions are loan spines), a failing gate is a failing crossing `Y` in the step's own
      field (`Env.drCrossFail_m440B`). Every producer goes through `Env.progress_dr_m440B`: a step
      at the outer level of its field's typing (`Env.FoldDeadRightOuter_m440B`: structural path,
      dead borrow typed by the field type's own node) makes progress
      (`Env.progress_drOuter_m440B`: at an endable entry root and the empty index the field type is
      dead-good, so `Y`'s node is live or a Dead-Right crossing lies strictly above the written
      node — VIS-DEAD at the step's fold, `Value.visDeadK_m440B` — where the outer-level
      DEAD-RIGHT-F at the first such crossing is strictly shorter; induction). Owed now only at
      (R-NS) a step not at the outer level (a tied level below Subtype-Cons-Adt, ESC-WRAP's
      forgetting stop: `progress_foldDRT_m239B` at a level `≠ []`, `progress_forgStop_m404B`,
      `progress_forgStopG_m438B`), (R-IDX) a non-empty index (DRCROSS-SURG), (R-CR) a binding that is
      not an endable entry root (the call-return End's `NoHard` roots), or (R-LIVE) a failing
      crossing whose node in the field type is a live mutable-borrow type below its view — crate KBH
      (m429I cp. 2), where the step owed is RAISE-DR one fold out (not produced). Verdict:
      **UNKNOWN**; READ at a reachable state only at R-LIVE (KBH), TRUE there (m429I).
      **Round m465A (`reports/bc3-wA-m465.md`): new premise `hnrd` (no RAISE-DR step at all, as
      `arbCurStep_m323I`), `hres : Env.OutDRRes_m465A …` (R-NS refined).** (1) Both readers take any
      RAISE-DR step first. At crate KBH the step one fold out exists — m396B's test failed there
      only because it forbade a selected borrow crossed on the whole Dead-Right path, the leaf `Y`
      included; the leaf-gated producer `Env.PostWalkStepRD_m385I.of_raiseDRL_m465A`
      (`Cleanup/RaiseDRLeaf465.lean`) builds it (regression `M429IKBH.kbh_rd_m465A`,
      `Tests/M465AKBHRegScratch.lean`, kernel-checked) — so the row is NOT read at KBH. (2) R-NS:
      VIS-DEAD is run at the failing crossing `Y` itself (`Value.visDeadNS_m465A`): a Dead-Right at
      or above `Y` gives the strictly shorter outer-level DEAD-RIGHT-F (proved, through
      `Env.progress_drOuter_m440B`); R-NS is now read only when, at the empty index of an endable
      entry root, `Y`'s path is not structural or `Y`'s position has a shape of
      `Env.OutDRNSShape_m465A` — (NH) a non-structural node of the field type on `Y`'s path (a
      tied level below Subtype-Cons-Adt, a type variable), (NB) a non-borrow node at `Y` (`⊥`: a
      forgetting stop at `Y`, a loan layer), (LIVE) a live node below `Y`'s view, (DC) a dead
      congruence node whose current the new content misses. Owed now: R-NS (those shapes), R-IDX,
      R-CR, R-LIVE, each WITHOUT any RAISE-DR step. Verdict: **UNKNOWN**; no reachable read known
      (KBH, the only crated read, now takes RAISE-DR); TRUE-argued at R-LIVE by VIS-DEAD's
      composition through nested headers (m429I cp. 3), which would produce the RAISE-DR step.
      **Round m471B (`reports/bc3-wB-m471.md`): the row owes an ORDERED step and `hnrd` is "no RAISE-DR
      step keeping the trigger cover"** (the readers take a RAISE-DR step only when it keeps the
      cover); read at more states. Verdict: **UNKNOWN**. -/
  | deadRightUngated {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {Ω₂ : Env}
      (hfd : Env.FoldDeadRightAt D Δ (Γ.endLifetimes Alpha) i Ω₁ Ω₂)
      (hng : ¬ Env.DrStepGated_m20w3 D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ i Ω₂) {x : String} {root : Value}
      {W : PathElems} (hb : Ω₁.bindings[i]? = some (.named x, root))
      (htrig : Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W)
      (hcur : i < Ω₁.curFrame.bindings.length)
      (hres : Env.OutDRRes_m465A D Δ Γ (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Alpha Ω₀ Ω₁ i Ω₂)
      (hnrd : ¬ ∃ Ω₃, Env.PostWalkStepRD_m385I D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₃ ∧
          (Env.TrigCov_m466B D Δ (Γ.endLifetimes Alpha) Ω₁ →
            Env.TrigCov_m466B D Δ (Γ.endLifetimes Alpha) Ω₃)) :
      Env.ProgressOpen D (∃ Ω₃, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₃ ∧ Env.WalkLex Ω₃ Ω₁)

/-- TODO(selfref): **the open cases of the walk's progress** (`Env.ProgressOpen`, round m7; the
    former `Env.postWalk_progress_TODO`): the walk's progress' only open obligation. Round m33
    (w2): also F-a1's release of the run's pending landed subjects (`pendingReleaseM33`,
    TRUE-argued; round m40, w3: narrowed to the walk's pending carry and landing,
    `pendingWalkM40`; round m41, w3: split into the run half `pendingRunLanded_m41w3` and the per-step
    `walkStepQ_m41w3`, both TRUE-argued, m43–m47; (N1) dropped, m47; round m49, w3: the run half
    is proved, `Call.Env.pendingRunLanded_m49w3` in `MetadataChoice.lean`, and the constructor is
    gone; round m183A: the per-step `walkStepQ_m41w3` is proved, `Env.PostWalkStep.walkStepQ_m163B`
    in `Cleanup/WalkStepQ183.lean` (ARL-LIFT case m163B), and the constructor is deleted). Round m127I: `deadSiteLanded` deleted (its only consumer, the conjunct `Env.P3DK` of
    `Env.postPhaseWalk_kit`, was discarded by that lemma's only caller). **Staleness note (round
    m127I, not re-examined):** the rows taking `Env.ProgressPremises` read the whole
    `Env.SimInvariant` at the End's entry, which rounds m90I / m98I (no stored current-frame or
    held landing clause: `loans_landed` / `promise_landed` are only `Env.LoansLandedOuter` /
    `Env.PromiseLandedOuter`, the current frame derived in the weaker EC form) and m114D
    (`fks_view_hid` in place of `fks_view_all`) made weaker; their TRUE-argued verdicts were
    written before those rounds and were not re-checked against the weaker premise. Round m136D
    (`reports/bc3-wD-m135.md` plan P1–P2, `reports/bc3-wD-m136.md`): the walk order is no longer
    part of the step; T2 dropped; `realizeActDeresFold` deleted (proved,
    `Env.SimInvariantCore.guardOfCore_m136D`); the dispatch ranges over realizable sites of named
    bindings (`Value.RealizableSiteRA_m135D`), and `realizeRF`, `realizeActDeres`,
    `realizeActArl` (false at instances the walk itself creates, `reports/m135D-part-A.md`) are
    deleted; `candidate` restated on `Env.WrapDoneL` with the new row `fksDeltas_m135D`. Round
    m139A (`reports/bc3-wD-m138.md` plan W1, `reports/bc3-wA-m139.md`): `deadRightAnchored`
    deleted (vacuous, `Env.HiddenWf.foldAnchor_none_m139A`), `ζ := none` in the dispatch and the
    rows `leafSharedOuter_m135D`, `leafSharedCur_m135D`, `realizeRFFold`, `arlIndex_m135D`,
    `actRecheckEsc`; the VML leaf clause guarded to outer frames; `realizeRFRoute` restated
    (outer, non-visible anchor). Round m141A (`reports/bc3-wA-m141.md`, W3 of
    `reports/bc3-wD-m140.md`): `fksDeltas_m135D` deleted (FALSE at TC3-ARB(b)), replaced by
    `fksOuterView_m138D` (TRUE-argued) and `fksRRest_m140D` (UNKNOWN, TRUE-argued; round
    m332A: replaced by `fksRRestOuter_m323I` and `arbCurStep_m323I`); the walk's
    `Done` is `Env.WrapDoneRW_m140D`; the dispatch is trigger-driven (`candidate` →
    `candidateT`; the RA rows take `Env.SiteOnTrigger_m140D`); W4: the walk step has the
    ARL-LIFT disjunct `Env.PostWalkStepAL_m140D` and `arlIndex_m135D` (FALSE at SACT) is replaced
    by `arlDescent_m140D` (UNKNOWN, TRUE-argued on the main case). Round m208A
    (`reports/bc3-wA-m208.md`, repair of `reports/bc3-wC-m206.md`): `leafSharedOuter_m135D`,
    whose clause (U) was FALSE at its premises at the reachable crate KU2, is restated as
    `leafSharedOuter_m206C` (premise `hnb`; (U) proved, `Env.CrossedUnburied.of_siteOnTrigger_m208A`;
    owes (G), (S): UNKNOWN), and `candidateT` as `candidateT_m206C` (weaker `hno`: every realizable
    site on the trigger's path is buried below a `⊥` of an outer binding; UNKNOWN); the dispatch
    `Env.postWalk_progress_m7w3` splits on the burial of the outermost site. Round m239B
    (`reports/bc3-wB-m239.md`, repair of `reports/bc3-wI-m236.md`): `realizeRFRoute` (FALSE at its
    use at crate KRF) and `realizeRFFold` (FALSE at its use at crate KDRN) — and with them
    `arlDescent_m140D`, `actRecheckEsc` — take the premise `¬ Env.FoldDeadRightSomewhereT_m239B …`;
    the dispatch takes DEAD-RIGHT-F at such a crossing first (`Env.progress_foldDRT_m239B`, proved);
    at KRF and KDRN that step is gated and no row is read. Open finding (m236I (2)): rows
    `candidateT_m206C` and `Env.WalkOpen.walkCarry_m139A` cannot both hold at crate KRES (FALSE
    jointly; under investigation). No other row of this inductive is known false at its premises
    at a reachable state. Round m320B (row 1 of the plan of `reports/bc3-wI-m317.md`):
    `fksOuterView_m138D` deleted — a theorem at its premises (`Env.fksOuterView_of_premises_m317I`:
    its subject, view hidden and `α₀` not, does not exist at a well-formed state with `hidden_wf`;
    m234I / m247A's "UNKNOWN at the corner (C1)/(C2)" was wrong, the corner is empty).
    Round m386B (`reports/bc3-wB-m386.md`; plan P1–P4 of `reports/bc3-wI-m381.md` with the
    verdicts of `reports/bc3-wC-m383.md`): 10 → 7 rows. Deleted: `leafSharedOuter_m206C` and
    `realizeRFRoute` (vacuous at every use: the RA dispatch reads only at a current-frame binding,
    `hcur`; their outer guards contradict it) and `actRecheckEsc` (merged into `arlDescent_m140D`,
    which drops `hoff` and concludes "descent state or walk step"). `hcur` added to
    `realizeRFFold` (guarded conjunct dropped), `arlDescent_m140D`, `deadRightUngated` (now
    site-free: a trigger subject in place of `Env.SiteOnTrigger_m140D`). `fksRRestOuter_m323I`
    narrowed to outer activated content (`Env.FksV2RRestOuterAct_m386B`): FALSE at a use at crate
    KOAB (m383C), closes only through V1. `candidateT_m206C` restated at the reduced current-frame
    subject with the premise "no tied Dead-Right crossing" (the dispatch's no-site branch takes
    DEAD-RIGHT-F first: the repair of crate KDR, where the row was FALSE at a use), concluding any
    walk step: still FALSE at a use at crate KD3C (m383C, pending RAISE-DR). Round m438B
    (`reports/bc3-wB-m438.md`): `arlDescent_m140D` and `realizeRFFold` narrowed (the forgetting
    stop above the activation site's own reservation is an ARL-LIFT step; DEAD-RIGHT-F at a
    forgetting stop in every transparent direction); rows unchanged in number. Round m440B
    (`reports/bc3-wB-m440.md`, route OUT-DR of `reports/bc3-wI-m429.md`): G-IFHC (`Env.WalkGate`)
    and G-LS (`Env.DrStepGated_m20w3`); `deadRightUngated` narrowed to its residue
    (`Env.OutDRRes_m440B`: R-NS, R-IDX, R-CR, R-LIVE) by OUT-DR at the outer level
    (`Env.progress_drOuter_m440B`); `leafSharedCur_m135D`'s selection narrowed by G-IFHC; rows
    unchanged in number. Round m465A (`reports/bc3-wA-m465.md`): `deadRightUngated` takes `hnrd`
    (no RAISE-DR step; crate KBH now takes the leaf-gated RAISE-DR one fold out,
    `Env.PostWalkStepRD_m385I.of_raiseDRL_m465A`) and its R-NS residue is refined by VIS-DEAD at the
    failing crossing (`Env.OutDRRes_m465A`); `leafSharedCur_m135D` concludes "(G) or a walk step"
    (step 4 of m429I's plan); rows unchanged in number. -/
theorem Env.ProgressOpen.residue_TODO {p : Prop} (h : Env.ProgressOpen D p) : p := by
  sorry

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

/-- **No RightForget stop with an exact image strictly above the outermost site** (round m404B,
    ESC-WRAP (i)): a node `N` at a strict prefix `P₁` of the site path, typed by
    Subtype-MutableLoan-RightForget at a live lifetime `a` (`N ≤ τ'` in `kill(a)`, `N`
    forgettable inside), at which the declared field type's `StructAtD` image is `mut_loan a τ'`,
    is a realizable RightForget site (`Value.RealizableSiteRA_m135D`) strictly above the site,
    which the site's outermost clause refutes. -/
theorem Env.SiteOnTrigger_m140D.noRfAbove_m404B {Γ : BC.LftCtx} {Ω₀ Ω₁ : Env} {i : Nat}
    {root : Value} {Q Q₁ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hst : Env.SiteOnTrigger_m140D D Δ Γ Ω₀ Ω₁ i root (Q ++ .field k :: Q₁))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hP : vs[k].LoanSpineAlong false Q₁) {P₁ P₂ : PathElems} {N : Value} {A₁ : BC.LftSet}
    {a : Option Lifetime} {τ' : BC.Ty} (hQe : Q₁ = P₁ ++ P₂) (hP₂ : P₂ ≠ [])
    (hrN : Read vs[k] P₁ N) (hd : ¬ BC.LftDead (Env.hctx Γ Ω₁) a)
    (hkt : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω₁).killOpt a) A₁ N.toBC τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω₁) A₁ true N.toBC) :
    ¬ Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁
      (.mutLoan a τ') := by
  intro hS
  obtain ⟨ρ, rfl, hρ⟩ : ∃ ρ, a = some ρ ∧ BC.LftLive (Env.hctx Γ Ω₁) ρ := by
    cases a with
    | none => exact absurd (.emptyDead rfl) hd
    | some ρ =>
        refine ⟨ρ, rfl, ?_⟩
        by_contra hn
        exact hd (.dead rfl hn)
  subst hQe
  obtain ⟨e, P₂', rfl⟩ := List.exists_cons_of_ne_nil hP₂
  have hP₁ : vs[k].LoanSpineAlong false P₁ := Value.LoanSpineAlong.prefix_m322B hP
  have hwN : 0 < N.walkNodes :=
    (Value.LoanSpineAlong.suffix_m404B P₁ hP hrN).walkNodes_pos_m404B
  have hanc : root.TypeAnchor D (Q ++ [.field k]) vs[k]
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    ⟨Q, hQ, hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)),
      .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, none, φ, T_d, rfl, hrK, hT,
        List.getElem?_eq_getElem hk'⟩⟩
  have hS' : Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁
      (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') := by
    simpa only [BC.LftVar.monadLift_eq_ofOpt] using hS
  obtain ⟨-, -, -, hout⟩ := hst
  refine hout (Q ++ .field k :: P₁) (e :: P₂') (by simp) (by simp) ?_
  exact ⟨Q, P₁, k, T, n, αs, θ₀, τs, vs, ηs, none, φ, hk, _, rfl, hanc, hQ, hrK, hP₁,
    .inl ⟨N, ρ, τ', _, A₁, hS', hrN, hwN, hρ, hkt.toSubtype, hf, .refl rfl⟩⟩

/-- **No activation site strictly above the outermost site** (round m469B; the activation twin of
    `Env.SiteOnTrigger_m140D.noRfAbove_m404B`): an activation site (`Value.SiteAct`'s body,
    `Value.SiteActB_m469B`) of the declared field type at a strict prefix `P₀` of the site path is a
    realizable site (`Value.RealizableSiteRA_m135D`) strictly above the site, which the site's
    outermost clause refutes. -/
theorem Env.SiteOnTrigger_m140D.noActAbove_m469B {Γ : BC.LftCtx} {Ω₀ Ω₁ : Env} {i : Nat}
    {root : Value} {Q Q₁ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hst : Env.SiteOnTrigger_m140D D Δ Γ Ω₀ Ω₁ i root (Q ++ .field k :: Q₁))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hP : vs[k].LoanSpineAlong false Q₁) {P₀ S : PathElems} (hQe : Q₁ = P₀ ++ S) (hS : S ≠ []) :
    ¬ Value.SiteActB_m469B D Δ.toBC (Env.hctx Γ Ω₁) vs[k]
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₀ := by
  intro hsa
  subst hQe
  have hP₀ : vs[k].LoanSpineAlong false P₀ := Value.LoanSpineAlong.prefix_m322B hP
  have hanc : root.TypeAnchor D (Q ++ [.field k]) vs[k]
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    ⟨Q, hQ, hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)),
      .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, none, φ, T_d, rfl, hrK, hT,
        List.getElem?_eq_getElem hk'⟩⟩
  obtain ⟨-, -, -, hout⟩ := hst
  exact hout (Q ++ .field k :: P₀) S (by simp) hS
    ⟨Q, P₀, k, T, n, αs, θ₀, τs, vs, ηs, none, φ, hk, _, rfl, hanc, hQ, hrK, hP₀, .inr hsa⟩

/-- **A DEAD-RIGHT-F step lowers the walk's measure** (round m15, w3; the computation of
    `fold_pass_deadRightF`): the crossing `C` counted itself in `openMbCount`, the dead borrow
    counts nothing. -/
theorem Env.FoldDeadRightAt.walkLex_m15w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (h : Env.FoldDeadRightAt D Δ Γ i Ω Ω') : Env.WalkLex Ω' Ω := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, -, -, -, -, -, rfl⟩ := h
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hlt : out.openMbCount < root.openMbCount := by
    have hbQ : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
    have hbP : PathElem.bot ∉ P := hPf.var_bot_not_mem.2
    have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ)
    have h2 := hwP.openMbCount_add hrN hbP (Value.FoldedSpineAlong.noVml hPf)
    have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
    simp only [Value.openMbCount] at h1 h2
    omega
  exact Prod.Lex.left _ _ (Env.openMbCount_update_lt hget hlt)

/-- **DEAD-RIGHT-F at the outer level, with its data** (round m440B; `Env.FoldDeadRightAt.of_deadRightAlongP_m17w3`
    with the step's shape exposed, `Env.FoldDeadRightOuter_m440B`): the first crossing below the
    outer level is rewritten into the dead borrow whose type is the field type's node there, at a
    structural path strictly shorter than the crossing path `P`. -/
theorem Env.FoldDeadRightAt.of_deadRightAlongN_m440B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)) :
    ∃ out, Env.FoldDeadRightOuter_m440B D Δ Γ i Ω (Ω.update i out) P.length
      (Q ++ .field k :: P) := by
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
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQe, hσ₁, hτ₁, hodr, hfB, hcomp, hreb⟩ :=
    BC.SubtypeTF.DeadRightAlong.first_fdr hfwf (hsubBC.toTransFree hD hfwf) hdr
  obtain ⟨P₁, P₂, ℓ, α₀, α', τ_p_0, τ_p', w, rfl, rfl, hrC⟩ := hP.mutBorrow_of_toBC_drr hQe hσ₁
  have hP₁ : vs[k].StructAlong P₁ := Value.StructAlong.prefix_fdr hP hrC
  have hCto : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC = .mutBorrow α τ_p τ_c :=
    (Read.structAt_toBC hrC hP₁).det hσ₁
  -- the node's well-formedness, validity, hidden liveness and anchors
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine P₁ hP₁⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrC⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrC)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) := .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.StructAlong.foldedSpine P₁ hP₁).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  -- the forgettability, at the LLBCα index
  have hret := Value.alphaS_retarget (Γ := Γh) (Α' := ΑK) (f := vs[k]) P₁ hwfk hP₁
    (fun β hβ => .inr ⟨β, hβ, .reflOld rfl⟩)
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh ΑK vs[k] P₁) false
      (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC := hCto ▸ hfB.change_alpha hret
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  -- the target node
  have hwτ₁ := hτ₁.wellFormed hτkwf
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
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (hτ₁.allValid_wvs hτf)
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  -- the new node
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P₁) := by
    unfold Value.WellFormed
    exact ⟨hpc, hodr.1, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrC (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hwP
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
      cases Read.det hy hrC
      rfl
    · exact Value.StructAlong.hardInit_strict P' (hPS ▸ hP₁) hS hy
  have hlenP : P₁.length < (P₁ ++ .deref :: P₂).length := by simp
  exact ⟨out, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P₁, f', ℓ, α₀, α', τ_p_0,
    τ_p', w, β, τ'_p, τ'_c, hget, hQ, hrK, hwK, Value.StructAlong.loanSpine P₁ hP₁, hrC, hwP, hhard,
    fun _ => .mutBorrowDeadRight rfl hodr.1 (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre, rfl, hlenP, hP₁, (fun T_d' hT' hk'' => by
        cases hT.unique hT'
        exact hτ₁), PathElem.deref :: P₂, by simp⟩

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

/-- A larger location bound (round m471B). -/
theorem Env.FoldDeadRightOuter_m440B.extend_m471B {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} {m : Nat} {L₀ : PathElems} (h : Env.FoldDeadRightOuter_m440B D Δ Γ i Ω Ω' m L₀)
    (Y : PathElems) : Env.FoldDeadRightOuter_m440B D Δ Γ i Ω Ω' m (L₀ ++ Y) := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, hΩ, hlt, hS,
    hnode, Y₀, hY⟩ := h
  exact ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, hΩ, hlt, hS,
    hnode, Y₀ ++ Y, by rw [hY]; simp⟩

/-- The outer-level step, located (round m471B). -/
theorem Env.FoldDeadRightOuter_m440B.toAtL_m471B {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} {m : Nat} {L₀ : PathElems} (h : Env.FoldDeadRightOuter_m440B D Δ Γ i Ω Ω' m L₀) :
    Env.FoldDeadRightAtL_m471B D Δ Γ i Ω Ω' L₀ := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, hΩ, -, -, -,
    hY⟩ := h
  exact ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, hΩ, hY⟩

/-- **OUT-DR at the outer level** (round m440B, step 3 of the plan of `reports/bc3-wI-m429.md`): an
    outer-level DEAD-RIGHT-F (`Env.FoldDeadRightOuter_m440B`) at a current-frame binding with a
    trigger subject makes progress. Gated, it is a DRG step. Ungated, its failing crossing is in its
    own field (`Env.drCrossFail_m440B`, G-LS); at an endable entry root and an empty index the
    field type is dead-good (DEAD-GOOD, `Env.DeadGoodW_m403I.root_m409B`,
    `Value.foldFieldDeadGood_m409B`), so the crossed borrow's node is live (residue R-LIVE) or a
    Dead-Right crossing lies strictly above the written node (`Value.visDeadK_m440B`), where the
    outer-level DEAD-RIGHT-F at the first such crossing (`of_deadRightAlongN_m440B`) is strictly
    shorter: induction on the path length. The row `deadRightUngated` is read only at its residue
    `Env.OutDRRes_m440B` (R-IDX, R-CR, R-LIVE). -/
theorem Env.progress_drOuter_m440B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) {i : Nat} {x : String} {root : Value}
    (hb : Ω₁.bindings[i]? = some (.named x, root)) {W : PathElems}
    (htrig : Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W)
    (hcur : i < Ω₁.curFrame.bindings.length) {L₀ : PathElems}
    (hsafe : Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i L₀)
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    ∀ (m : Nat) {Ω₂ : Env}, Env.FoldDeadRightOuter_m440B D Δ (Γ.endLifetimes Alpha) i Ω₁ Ω₂ m L₀ →
      ∃ Ω₃, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₃ ∧ Env.WalkLex Ω₃ Ω₁ := by
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω₁ := hcons ▸ hc.core.wellFormedAndLive
  have hhw := hc.hiddenWf
  have hD : D.WellFormed := hwfL.declsWf
  intro m
  induction m with
  | zero =>
      intro Ω₂ h
      obtain ⟨x', root', out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
        β, τ'_p, τ'_c, -, -, -, -, -, -, -, -, -, -, -, -, -, hlt, -⟩ := h
      exact absurd hlt (Nat.not_lt_zero _)
  | succ m ih =>
      intro Ω₂ h
      have hfd := h.toAt
      by_cases hG : Env.DrStepGated_m20w3 D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ i Ω₂
      · exact ⟨_, h.toAtL_m471B.ordStep_m471B hG hsafe (hHA _), hfd.walkLex_m15w3⟩
      /- round m471B: a RAISE-DR step keeping the trigger cover -/
      by_cases hrd : ∃ Ω₃, Env.PostWalkStepRD_m385I D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₃ ∧
          (Env.TrigCov_m466B D Δ (Γ.endLifetimes Alpha) Ω₁ →
            Env.TrigCov_m466B D Δ (Γ.endLifetimes Alpha) Ω₃)
      · obtain ⟨Ω₃, h₃, hk₃⟩ := hrd
        exact ⟨Ω₃, ⟨.inr (.inr (.inr (.inr h₃))), hk₃⟩, h₃.walkLex⟩
      obtain ⟨x', root', out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
        β, τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, -, -, -, -, -, rfl, hlt, hS, hnode, Y₀,
        hY₀⟩ := h
      have hxr : x' = x ∧ root' = root := by
        rw [hb] at hget
        simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget
        exact ⟨hget.1.symm, hget.2.symm⟩
      obtain ⟨hx, hr⟩ := hxr
      subst x' root'
      set Γh := Env.hctx (Γ.endLifetimes Alpha) Ω₁
      have hhead : ∀ (e : PathElem) (R : PathElems) (nd' c' : Value),
          Write (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (e :: R) nd' c' →
          c' ≠ .deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) := by
        intro e R nd' c' hw hc'
        subst hc'
        cases hw with
        | _ => simp only [reduceCtorEq] at *
      obtain ⟨P₁, P₂, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, w₂, hPe, hr₁, hr₂, hsel, G, hle, -, hnt⟩ :=
        Env.drCrossFail_m440B hk hb hrK hwK hP hrN hwP hhead hG
      have hnt' : ¬ HasType D Δ Γh ∅ w₂ τ₂ := fun h' => hnt (BC.Subtype.mono hle h')
      have hres := fun (hr : Value.alphaAt Γh ∅ root Q ≠ ∅ ∨
          ¬ Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x ∨
          ∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
            (τ_p_0 τ_p : BC.Ty) (w w' : Value) (T_d : BC.TypeDecl) (_ : D.HasTypeDecl T T_d)
            (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
            (b : Option Lifetime) (p c : BC.Ty),
            P = P₁ ++ .deref :: P₂ ∧ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
            Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
            (Env.WalkGate D (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ i root Q
                α₀ α ∨ Env.DrMemberSel_m294A (Γ.endLifetimes Alpha) Ω₁ i α₀ α) ∧
            ¬ HasType D Δ Γh ∅ w' τ_p ∧
            BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁)
              (.mutBorrow b p c) ∧ ¬ BC.LftDead Γh b ∧ BC.LftGe Γh α b ∧
            ∃ b', b = some b' ∧ b' ∈ Ω₁.hidden ∧ b' ∉ ηs ∧
              b' ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes ∧
              (b' = α₀ ∨ b' ∈ Env.chain Ω₁ α₀)) =>
        Env.ProgressOpen.residue_TODO (.deadRightUngated hpp hfd hG hb htrig hcur
          ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', _, β, τ'_p, τ'_c, hb, hrK,
            hwK, rfl, hrN, hwP, .inr hr⟩ hrd)
      by_cases hΑ : Value.alphaAt Γh ∅ root Q = ∅
      swap
      · exact hres (.inl hΑ)
      by_cases hE : Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x
      swap
      · exact hres (.inr (.inl hE))
      /- DEAD-GOOD at the field's declared type, the field's typing at the empty index -/
      have hmem : (BC.Binder.named x, root) ∈ Ω₁.bindings := List.mem_of_getElem? hb
      have hl : Ω₁.lookup i = some root := by simp [Env.lookup, hb]
      have hwfR := hwfL.bindingsWf _ hmem
      have hgR := Env.DeadGoodW_m403I.root_m409B hdg hwfL hhw hb hcur hE
      have hwfK := Value.WellFormed.read_at_spine hrK hwfR hQ
      have hwfK₀ := hwfK
      obtain ⟨T_d, hTd, -, -, hτs, -, -, -, hlen, -, hty, hvs, hτwf⟩ := hwfK₀
      simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
      have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
      have hgF := Value.foldFieldDeadGood_m409B hD hQ hrK hwfR (hhw.2.2.2 _ _ hmem)
        (Env.hiddenLive_of_lookup_hctx hl _) hgR hTd (List.getElem?_eq_getElem hk')
      have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
        ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
      have hFwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
        BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hTd hτs.symm hτwf k hk'
      have hsubBC : BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk'
      have hsubTF := hsubBC.toTransFree hD hfwf
      rw [hΑ] at hsubTF
      rcases Value.visDeadK_m440B hfwf hFwf hsubTF hgF hS (hnode T_d hTd hk') hrN hwP hPe hr₁ hr₂
          hnt' with hdr | ⟨b, p, c, hst, hlive, hge⟩
      · /- a Dead-Right crossing strictly above the written node: the outer-level DEAD-RIGHT-F at
           the first one is strictly shorter -/
        obtain ⟨out', h'⟩ := Env.FoldDeadRightAt.of_deadRightAlongN_m440B hwfL hhw hb hQ hrK hk
          hS hTd hk' (by rw [hΑ]; exact hdr)
        have h'' : Env.FoldDeadRightOuter_m440B D Δ (Γ.endLifetimes Alpha) i Ω₁
            (Ω₁.update i out') P.length L₀ := by
          rw [hY₀]
          exact h'.extend_m471B Y₀
        exact ih (h''.mono (by omega))
      · exact hres (.inr (.inr ⟨P₁, P₂, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, w₂, T_d, hTd, hk', b, p, c, hPe,
          hr₁, hr₂, hsel, hnt', hst, hlive, hge, Env.outDRLive_m440B hhw hwfL.toWellFormed hk hb
            hrK hcur hr₁ hsel hk' hst hlive hge⟩))

/-- **Every DEAD-RIGHT-F of the dispatch makes progress or reads the residue** (round m440B): at
    the outer level of its field's typing, by `Env.progress_drOuter_m440B`; otherwise a DRG step
    when gated, the row `deadRightUngated` at its residue R-NS otherwise. Round m465A: a RAISE-DR
    step first, if any; then VIS-DEAD at the failing crossing (`Value.visDeadNS_m465A`): a
    Dead-Right at or above it gives the outer-level DEAD-RIGHT-F there (`progress_drOuter_m440B`);
    the row is read at the refined R-NS (`Env.OutDRRes_m465A`), R-IDX or R-CR only. -/
theorem Env.progress_dr_m440B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) {i : Nat} {Ω₂ : Env} {L₀ : PathElems}
    (hfdL : Env.FoldDeadRightAtL_m471B D Δ (Γ.endLifetimes Alpha) i Ω₁ Ω₂ L₀) {x : String}
    {root : Value} (hb : Ω₁.bindings[i]? = some (.named x, root)) {W : PathElems}
    (htrig : Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W)
    (hcur : i < Ω₁.curFrame.bindings.length)
    (hsafe : Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i L₀)
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    ∃ Ω₃, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₃ ∧ Env.WalkLex Ω₃ Ω₁ := by
  have hfd := hfdL.toAt
  have hfd₀ := hfdL
  obtain ⟨x', root', out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, hΩ, Y₀,
    hY₀⟩ := hfd₀
  by_cases hsh : vs[k].StructAlong P ∧ ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
          (.mutBorrow β τ'_p τ'_c)
  · exact Env.progress_drOuter_m440B hpp hdg hb htrig hcur hsafe hHA (P.length + 1)
      ⟨x', root', out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
        τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, hΩ,
        Nat.lt_succ_self _, hsh.1, hsh.2, Y₀, hY₀⟩
  · by_cases hG : Env.DrStepGated_m20w3 D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ i Ω₂
    · exact ⟨_, hfdL.ordStep_m471B hG hsafe (hHA _), hfd.walkLex_m15w3⟩
    · /- round m471B: a RAISE-DR step keeping the trigger cover -/
      by_cases hrd : ∃ Ω₃, Env.PostWalkStepRD_m385I D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₃ ∧
          (Env.TrigCov_m466B D Δ (Γ.endLifetimes Alpha) Ω₁ →
            Env.TrigCov_m466B D Δ (Γ.endLifetimes Alpha) Ω₃)
      · obtain ⟨Ω₃, h₃, hk₃⟩ := hrd
        exact ⟨Ω₃, ⟨.inr (.inr (.inr (.inr h₃))), hk₃⟩, h₃.walkLex⟩
      /- round m465A (R-NS): VIS-DEAD at the failing crossing itself -/
      have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
      have hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω₁ :=
        hcons ▸ hc.core.wellFormedAndLive
      have hhw := hc.hiddenWf
      have hD : D.WellFormed := hwfL.declsWf
      have hxr : x' = x ∧ root' = root := by
        rw [hb] at hget
        simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget
        exact ⟨hget.1.symm, hget.2.symm⟩
      obtain ⟨hx, hr⟩ := hxr
      subst x' root'
      subst hΩ
      set Γh := Env.hctx (Γ.endLifetimes Alpha) Ω₁
      have hhead : ∀ (e : PathElem) (R : PathElems) (nd' c' : Value),
          Write (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (e :: R) nd' c' →
          c' ≠ .deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) := by
        intro e R nd' c' hw hc'
        subst hc'
        cases hw with
        | _ => simp only [reduceCtorEq] at *
      obtain ⟨P₁, P₂, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, w₂, hPe, hr₁, hr₂, hsel, G, hle, -, hnt⟩ :=
        Env.drCrossFail_m440B hk hb hrK hwK hP hrN hwP hhead hG
      have hnt' : ¬ HasType D Δ Γh ∅ w₂ τ₂ := fun h' => hnt (BC.Subtype.mono hle h')
      by_cases hΑ : Value.alphaAt Γh ∅ root Q = ∅
      swap
      · exact Env.ProgressOpen.residue_TODO (.deadRightUngated hpp hfd hG hb htrig hcur
          ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', _, β, τ'_p, τ'_c, hb, hrK,
            hwK, rfl, hrN, hwP, .inr (.inl hΑ)⟩ hrd)
      by_cases hE : Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x
      swap
      · exact Env.ProgressOpen.residue_TODO (.deadRightUngated hpp hfd hG hb htrig hcur
          ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', _, β, τ'_p, τ'_c, hb, hrK,
            hwK, rfl, hrN, hwP, .inr (.inr (.inl hE))⟩ hrd)
      /- DEAD-GOOD at the field's declared type, the field's typing at the empty index -/
      have hmem : (BC.Binder.named x, root) ∈ Ω₁.bindings := List.mem_of_getElem? hb
      have hl : Ω₁.lookup i = some root := by simp [Env.lookup, hb]
      have hwfR := hwfL.bindingsWf _ hmem
      have hgR := Env.DeadGoodW_m403I.root_m409B hdg hwfL hhw hb hcur hE
      have hwfK := Value.WellFormed.read_at_spine hrK hwfR hQ
      have hwfK₀ := hwfK
      obtain ⟨T_d, hTd, -, -, hτs, -, -, -, hlen, -, hty, hvs, hτwf⟩ := hwfK₀
      simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
      have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
      have hgF := Value.foldFieldDeadGood_m409B hD hQ hrK hwfR (hhw.2.2.2 _ _ hmem)
        (Env.hiddenLive_of_lookup_hctx hl _) hgR hTd (List.getElem?_eq_getElem hk')
      have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
        ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
      have hFwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
        BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hTd hτs.symm hτwf k hk'
      have hsubBC : BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk'
      have hsubTF := hsubBC.toTransFree hD hfwf
      rw [hΑ] at hsubTF
      by_cases hS₁ : vs[k].StructAlong P₁
      swap
      · exact Env.ProgressOpen.residue_TODO (.deadRightUngated hpp hfd hG hb htrig hcur
          ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', _, β, τ'_p, τ'_c, hb, hrK,
            hwK, rfl, hrN, hwP, .inl ⟨hsh, hΑ, hE, P₁, P₂, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, w₂, T_d, hTd, hk',
              hPe, hr₁, hr₂, hsel, hnt', .inl hS₁⟩⟩ hrd)
      rcases Value.visDeadNS_m465A hfwf hFwf hsubTF hgF hS₁ hr₁ hnt' with hdr | hshape
      · /- a Dead-Right crossing at or above the failing crossing: the outer-level DEAD-RIGHT-F
           at the first one -/
        have hS₂ : vs[k].StructAlong (P₁ ++ [.deref]) :=
          Value.StructAlong.append hr₁ hS₁ (by simp [Value.StructAlong])
        obtain ⟨out', h'⟩ := Env.FoldDeadRightAt.of_deadRightAlongN_m440B hwfL hhw hb hQ hrK hk
          hS₂ hTd hk' (by rw [hΑ]; exact hdr)
        have h'' : Env.FoldDeadRightOuter_m440B D Δ (Γ.endLifetimes Alpha) i Ω₁
            (Ω₁.update i out') (P₁ ++ [PathElem.deref]).length L₀ := by
          rw [hY₀, hPe]
          have he : Q ++ PathElem.field k :: (P₁ ++ PathElem.deref :: P₂) ++ Y₀ =
              (Q ++ PathElem.field k :: (P₁ ++ [PathElem.deref])) ++ (P₂ ++ Y₀) := by simp
          rw [he]
          exact h'.extend_m471B (P₂ ++ Y₀)
        exact Env.progress_drOuter_m440B hpp hdg hb htrig hcur hsafe hHA _ h''
      · exact Env.ProgressOpen.residue_TODO (.deadRightUngated hpp hfd hG hb htrig hcur
          ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', _, β, τ'_p, τ'_c, hb, hrK,
            hwK, rfl, hrN, hwP, .inl ⟨hsh, hΑ, hE, P₁, P₂, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, w₂, T_d, hTd, hk',
              hPe, hr₁, hr₂, hsel, hnt', .inr hshape⟩⟩ hrd)

/-- **ESC-WRAP's DEAD-RIGHT-F as walk progress** (round m404B): the good case of
    `ArlEsc_m329A.split_m404B` in the field `k` of a fold anchor of a current-frame binding with a
    trigger subject is a DEAD-RIGHT-F step (`Env.FoldDeadRightAt.of_forgStop_m404B`): a DRG step
    when gated, row `deadRightUngated` otherwise. -/
theorem Env.progress_forgStop_m404B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hb : Ω₁.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) {W : PathElems}
    (htrig : Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W)
    (hcur : i < Ω₁.curFrame.bindings.length)
    {P₁ R₁ R₂ : PathElems} {N : Value} {A₁ : BC.LftSet} {t₁ : BC.Ty} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hL : vs[k].LoanSpineAlong false (P₁ ++ (R₁ ++ .deref :: R₂))) (hrN : Read vs[k] P₁ N)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) A₁ false N.toBC)
    (hrule : ∀ N' : Value,
      BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) A₁ false N'.toBC →
      BC.Compat D N'.toBC N.toBC →
      BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) A₁ N'.toBC t₁)
    (hreb : ∀ u v', BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) A₁ u.toBC t₁ →
      Write vs[k] P₁ u v' →
      BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) v'.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hfs : N.FSpine_m404B R₁) (hrY : Read N R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hhard : vs[k].HardFreeAlong_m404B (P₁ ++ R₁))
    (hsafe : Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i (Q ++ .field k :: (P₁ ++ R₁)))
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hL' : vs[k].LoanSpineAlong false (P₁ ++ R₁) :=
    Value.LoanSpineAlong.prefix_m322B (S := .deref :: R₂) (by simpa using hL)
  obtain ⟨out, hfd⟩ := Env.FoldDeadRightAt.of_forgStop_m404B
    (hcons ▸ hc.core.wellFormedAndLive) hc.hiddenWf hk hb hQ hrK hL' hrN hfN hrule
    (fun u v' hu hw T_d' hT' hk'' => by
      cases hT.unique hT'
      exact hreb u v' hu hw) hfs hrY hhard
  exact Env.progress_dr_m440B hpp hdg hfd hb htrig hcur hsafe hHA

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

/-- **R-LEAF-SHARED assembled** (round m136D): the rows `leafSharedOuter_m135D` (outer frames)
    and `leafSharedCur_m135D` (current frame, (G) at hidden initial lifetimes only; (S), (U) and
    the gate's restriction proved, port of `m135DD_leafShared_cur`). Round m208A: the outer row
    is `leafSharedOuter_m206C` (premise `hnb`, the dispatch's branch condition); (U) is proved at
    both frames (outer: `Env.CrossedUnburied.of_siteOnTrigger_m208A`). Round m386B (P1 of
    `reports/bc3-wI-m381.md`, m381I's `leafShared_cur_m381I`): the premise is the dispatch's
    `hcur` (every caller has it), so only `leafSharedCur_m135D` is read and the outer row is
    deleted. Round m465A: the row concludes "(G) or a walk step"; this reader takes `hnst` (no walk
    step), which its callers decide first, returning the step when there is one. -/
theorem Env.ProgressOpen.leafShared_m136D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
    {root out f' u nd : Value} {Q P : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P u) (hwP : Write vs[k] P nd f')
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out)
    (hst : Env.SiteOnTrigger_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i root
      (Q ++ .field k :: P))
    (hcur : i < Ω₁.curFrame.bindings.length)
    (hnst : ¬ ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁) :
    Value.WalkCrossBad_m22w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q)
        (Env.WalkGate D (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ i
          root Q) T n αs τs ηs none k vs[k] f' P ∧
      Env.WalkSpineOk (Γ.endLifetimes Alpha) Ω₁ i
        (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P) ∧
      Env.CrossedUnburied D Ω₁ i root (Q ++ .field k :: P) := by
  have hG := (Env.ProgressOpen.residue_TODO
    (.leafSharedCur_m135D hpp hk hb hQ hrK hP hrN hwP hwK hst hcur)).resolve_right hnst
  exact ⟨fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe hr hr' hsel =>
      hG P₁ P₂ ℓ α₀ α τ_p_0 τ_p w w' hPe hr hr' (Env.WalkGate.curNH_m440B hcur hsel),
    Env.WalkSpineOk.cur_m136D _ _ hcur, Env.CrossedUnburied.cur_m136D _ _ hcur⟩

/-- **The off-route activation branch of the dispatch after W4** (round m141A, W4c; port of
    m140D §6, with the site premise `Env.SiteOnTrigger_m140D` of W3b): from the descent state (the
    row `arlDescent_m140D`) and the existing rows `leafShared*` (through
    `Env.ProgressOpen.leafShared_m136D` and `Value.WalkCrossTracked.of_bad_m22w3`), an ARL-LIFT step
    lowering the measure. No guard at the value index, no `actRecheckEsc`. -/
theorem Env.progress_arlLift_m140D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
    (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
    {root : Value} {Q P : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hb : Ω₁.bindings[i]? = some (.named x, root)) (hcur : i < Ω₁.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hst : Env.SiteOnTrigger_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i root (Q ++ .field k :: P))
    (hnb : ¬ (Ω₁.curFrame.bindings.length ≤ i ∧ root.BelowBotD D (Q ++ .field k :: P)))
    (hdesc : Env.ArlDescent_m140D D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q P T n αs τs vs
      ηs k hk α β τ_p v_c (latestFuture τ_f τs_l))
    (hnst : ¬ ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁)
    (hsafe : Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i (Q ++ .field k :: P))
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    ∃ Ω₂, Env.PostWalkStepAL_m140D D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ ∧
      (Env.TrigCov_m466B D Δ (Γ.endLifetimes Alpha) Ω₁ →
        Env.TrigCov_m466B D Δ (Γ.endLifetimes Alpha) Ω₂) := by
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hD : D.WellFormed := (hcons ▸ hc.core.wellFormedAndLive).declsWf
  refine Env.PostWalkStepAL_m140D.of_descent hc hk hb hcur hQ hrK hP hrc hdesc
    (fun u f' out hwP hwK hwfK' => ?_) (Env.WalkPathUnburied_m298B.of_siteOnTrigger hst hb hnb)
    hsafe hHA
  obtain ⟨hbad, hspine, hunb⟩ :=
    Env.ProgressOpen.leafShared_m136D hpp hk hb hQ hrK hP hrc hwP hwK hst hcur hnst
  exact ⟨Value.WalkCrossTracked.of_bad_m22w3 hD hk hwfK' hbad, hspine, hunb⟩

/-- **A forgetting stop above the activation site's own reservation, reached through a
    forgettability-transparent path, gives an ARL-LIFT step** (round m438B, ESC-WRAP (iii) at the
    site). -/
theorem Env.progress_forgSite_m438B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
    {root : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {τ : BC.Ty} (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hs : Value.SiteAct D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) vs[k] τ Q₁)
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
    {vis : Bool} {τs_l : List BC.Ty}
    (hrc : Read vs[k] Q₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hP : vs[k].LoanSpineAlong false Q₁)
    (hst : Env.SiteOnTrigger_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i root
      (Q ++ .field k :: Q₁))
    (hcur : i < Ω₁.curFrame.bindings.length)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {P₁ R : PathElems} {N : Value} {A₁ : BC.LftSet} {t₁ : BC.Ty} (hQe : Q₁ = P₁ ++ R)
    (hrN : Read vs[k] P₁ N)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) A₁ false N.toBC)
    (hrule : ∀ N' : Value,
      BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) A₁ false N'.toBC →
      BC.Compat D N'.toBC N.toBC →
      BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) A₁ N'.toBC t₁)
    (hreb : ∀ u v', BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) A₁ u.toBC t₁ →
      Write vs[k] P₁ u v' →
      BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) v'.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hfs : N.FSpine_m404B R)
    (hsafe : Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i (Q ++ .field k :: Q₁))
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω₁ := hcons ▸ hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  subst hQe
  obtain ⟨N₀, hrN₀, hrY⟩ := Read.split hrc
  cases Read.det hrN₀ hrN
  /- well-formedness of the stop node and of the reservation -/
  have hmem : (BC.Binder.named x, root) ∈ Ω₁.bindings := List.mem_of_getElem? hb
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hNkwf : N.toBC.WellFormed D Δ.toBC := by
    have hKspineN : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
        (.field k :: P₁) :=
      ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _
        (Value.LoanSpineAlong.prefix_m322B hP)⟩
    exact ((Value.WellFormed.read_at_spine
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspineN).weak hD).toBCWF
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: (P₁ ++ R)) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩) hwfK hKspine
  unfold Value.WellFormed at hnwf
  obtain ⟨hαα₀, hβ₀β, hα₀β₀, -⟩ := hnwf
  have hwp : τ_p.WellFormed D Δ.toBC := hc.resPromWf_m329A hk hb hQ hrK hP hrc
  /- the reservation's forgettability below the stop -/
  obtain ⟨Α', ins', hfY, hwY, hrebF⟩ :=
    BC.Forgettable.fspine_m404B hD R N _ hfs hrY hNkwf A₁ false hfN
  have hhY := hfY.forgetHead hD hwY
  simp only [Value.toBC, BC.ForgetHead, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.toFree?_ofOpt] at hhY
  obtain ⟨⟨hsubk, hfvc⟩, hinsβ, hfF, -⟩ := hhY
  /- the guard: the site's own (inside an indirection), or the content's (dead reservation) -/
  have hguard : ∃ (Αn : BC.LftSet) (e₀ : BC.Ty),
      BC.Subtype D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α Αn) v_c.toBC e₀ ∧
      BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ false
        (.mutBorrow none τ_p e₀) ∧
      (ins' = true ∨ (Αn = ∅ ∧ BC.LftDead (Env.hctx (Γ.endLifetimes Alpha) Ω₁) β)) := by
    cases ins' with
    | true =>
        obtain ⟨ℓ', α₀', α', τ_p', v_c', vis', β₀', β', τ_f', τs_l', τQ, e₀, ΑQ, -, hrc', hg, hf,
          -⟩ := hs
        cases Read.det hrc hrc'
        exact ⟨ΑQ, e₀, hg, hf, .inl rfl⟩
    | false =>
        have hβd := hinsβ.resolve_left Bool.false_ne_true
        have hαd : BC.LftDead (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α := by
          by_contra hnd
          have hlα : BC.LftLiveOpt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α := by
            cases α with
            | none => exact absurd (.emptyDead rfl) hnd
            | some a =>
                by_contra hn
                exact hnd (.dead rfl hn)
          exact BC.LftDead.not_liveOpt_m438B hβd (BC.LftLiveOpt.of_le hlα ((hαα₀.trans hα₀β₀).trans hβ₀β))
        rw [BC.LftCtx.kill_eq_of_dead hαd] at hsubk
        exact ⟨∅, v_c.toBC, .refl, .mutBorrow (β := none) rfl hsubk hfvc.change_alpha_inside,
          .inr ⟨rfl, hβd⟩⟩
  obtain ⟨Αn, e₀, hcont₀, hfv₀, hok⟩ := hguard
  /- ARL-LIFT, as `Env.PostWalkStepAL_m140D.of_descent` -/
  obtain ⟨e, hcont, hfv, hcomp, hpe, hwe, hve⟩ := hc.guardNormalize_m136D hk hb hQ hrK hP hrc
    (fun β hβ => .inr (BC.LftSet.mem_filterLe.mp hβ).1) hcont₀ hfv₀
  obtain ⟨L, hfresh, hout, hcov, hLv, hLle⟩ :=
    exists_arlLift_wraps_m140D (Env.hctx (Γ.endLifetimes Alpha) Ω₁) Αn Ω₁.loanSet
      (fun γ _ => lftDead_or_valid_m329A _ γ)
  obtain ⟨f', hwP⟩ := read_write_exists hrc (Value.shrWrap_m117C L (.activatedResLoan none τ_p e β
    (latestFuture τ_f τs_l) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hwm : (BC.Ty.mutBorrow none τ_p e).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpe, hwp, hwe, by simp [BC.LftVar.ClosedIn]⟩
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt none)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    obtain ⟨N₁, N', hrN₁, hwN, hwP₁⟩ := Write.split hwP
    cases Read.det hrN₁ hrN
    have hfu : BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) Α' ins'
        (Value.shrWrap_m117C L (.activatedResLoan none τ_p e β (latestFuture τ_f τs_l)
          (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))).toBC := by
      rcases hok with hins | ⟨rfl, hβd⟩
      · subst hins
        exact Value.arlLift_forgIn_m438B hD hwm hfv (fun _ => hfF.change_alpha_inside) L Α'
      · have hL0 : L = [] := by
          cases L with
          | nil => rfl
          | cons p L =>
              obtain ⟨δ, hδ, -⟩ := hLle p List.mem_cons_self
              simp at hδ
        subst hL0
        obtain ⟨hsub, hfc⟩ := BC.Forgettable.mutBorrow_inv (β := none) hD hwm hfv
        simp only [Value.shrWrap_m117C, Value.toBC]
        exact .resLoan rfl (.mutBorrow (β := none) rfl hsub hfc.change_alpha_inside)
          (.mutLoan rfl hfF (.inr hβd))
    have hce : BC.Compat D v_c.toBC e := hcont.toCompat_target hD hwe
    have hcu := Value.arlLift_compat_m438B (ℓ := ℓ) (α₀ := α₀) (β₀ := β₀) (α := α) (β := β)
      (vis := vis) hpe hcomp hce L
    have hN'f := hrebF _ N' hfu hwN
    have hN'c := BC.Compat.fspine_m404B R N _ hfs hrY hNkwf _ N' hwN hcu
    exact (hreb N' f' (hrule N' hN'f hN'c) hwP₁).toSubtype
  obtain ⟨hwfK', hstep⟩ := Env.PostWalkStepAL_m140D.of_guard
    (Tr := fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) hc hk hb hcur hQ hrK hP hrc L
    hfresh hout hcov hLv hcont hfv hcomp hpe hwe hve hwP hre hwK
  by_cases hstp : ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁
  · exact hstp
  obtain ⟨hbad, hspine, hunb⟩ :=
    Env.ProgressOpen.leafShared_m136D hpp hk hb hQ hrK hP hrc hwP hwK hst hcur hstp
  have hlu := Env.WalkPathUnburied_m298B.of_siteOnTrigger hst hb
    (fun h => absurd h.1 (by omega)) (E := True)
  have hcr := Value.WalkCrossTracked.of_bad_m22w3 hD hk hwfK' hbad
  have hAL := hstep hcr hspine hunb hlu
  /- round m471B: the step is located at the site, a safe location -/
  obtain ⟨hh, ha⟩ := hHA _ (.inr (.inr (.inl hAL)))
  exact ⟨_, Env.OrdStep_m466B.of_fieldLeaf_m471B hk (.inr (.inr (.inl hAL))) hb hQ hrK hwK hP hrc
    hwP (Value.subjBackR_shrWrapArl_m471B (Pc := []) L)
    (hcr.hx_m471B fun _ _ _ _ _ _ he => by cases he) hsafe hh ha, hAL.walkLex⟩

/-- **ESC-WRAP's DEAD-RIGHT-F as walk progress, in any transparent direction** (round m438B;
    `Env.progress_forgStop_m404B` with the mutable borrow read at any forgettability-transparent
    path `R₁` below the stop node, not only towards the site): a DRG step when gated, row
    `deadRightUngated` otherwise. -/
theorem Env.progress_forgStopG_m438B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) (hb : Ω₁.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) {W : PathElems}
    (htrig : Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W)
    (hcur : i < Ω₁.curFrame.bindings.length)
    {P₁ R₁ : PathElems} {N : Value} {A₁ : BC.LftSet} {t₁ : BC.Ty} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hL : vs[k].LoanSpineAlong false (P₁ ++ R₁)) (hrN : Read vs[k] P₁ N)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) A₁ false N.toBC)
    (hrule : ∀ N' : Value,
      BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) A₁ false N'.toBC →
      BC.Compat D N'.toBC N.toBC →
      BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) A₁ N'.toBC t₁)
    (hreb : ∀ u v', BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) A₁ u.toBC t₁ →
      Write vs[k] P₁ u v' →
      BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) v'.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hfs : N.FSpine_m404B R₁) (hrY : Read N R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hhard : vs[k].HardFreeAlong_m404B (P₁ ++ R₁))
    (hsafe : Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i (Q ++ .field k :: (P₁ ++ R₁)))
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  obtain ⟨out, hfd⟩ := Env.FoldDeadRightAt.of_forgStop_m404B
    (hcons ▸ hc.core.wellFormedAndLive) hc.hiddenWf hk hb hQ hrK hL hrN hfN hrule
    (fun u v' hu hw T_d' hT' hk'' => by
      cases hT.unique hT'
      exact hreb u v' hu hw) hfs hrY hhard
  exact Env.progress_dr_m440B hpp hdg hfd hb htrig hcur hsafe hHA

/-- **The descent state at an off-route activation site** (round m329A; the content of the row
    `arlDescent_m140D`, ported): the field's own typing (the fold anchor's well-formedness at its
    declared field type) is made trans-free and descended along the site path `Q₁`
    (`arlDesc_m329A`); at the reservation's Subtype-ReservedLoan-Left the derivation's index, guard
    and rebuild are the descent state. The narrowed row is read only where the descent stops
    (`ArlEsc_m329A`). Same premises as the row (the trigger premises are not used by the
    descent). Round m386B (P2 of `reports/bc3-wI-m381.md`): no route premise (the row is merged
    with the former `actRecheckEsc` and read on the route too), the premise `hcur`, and the
    conclusion "descent state or walk step" (the row's). Round m438B: the stops are split by
    `ArlEsc_m329A.split_m438B`: DEAD-RIGHT-F in any transparent direction below a forgetting stop
    (`Env.progress_forgStopG_m438B`), ARL-LIFT through a forgetting stop above the site's own
    reservation (`Env.progress_forgSite_m438B`), the row at the residue `ArlEscRes_m438B`. -/
theorem Env.ProgressOpen.arlDescent_m329A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) {i : Nat} {x : String}
    {root : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {τ : BC.Ty} (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hs : Value.SiteAct D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) vs[k] τ Q₁)
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
    {vis : Bool} {τs_l : List BC.Ty}
    (hrc : Read vs[k] Q₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hP : vs[k].LoanSpineAlong false Q₁)
    (hst : Env.SiteOnTrigger_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i root
      (Q ++ .field k :: Q₁))
    (hnT : ¬ Env.FoldDRTSafe_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i root)
    (hcur : i < Ω₁.curFrame.bindings.length)
    (houtS : ∀ W₁ Z₁, Q ++ .field k :: Q₁ = W₁ ++ Z₁ → Z₁ ≠ [] →
      ¬ Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W₁)
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    Env.ArlDescent_m140D D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q Q₁
        T n αs τs vs ηs k hk α β τ_p v_c (latestFuture τ_f τs_l) ∨
      ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hD : D.WellFormed := (hcons ▸ hc.core.wellFormedAndLive).declsWf
  obtain ⟨-, hwfK⟩ := hc.anchorFacts_m10w3 hb hQ hrK
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := id hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by omega
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  rcases arlDescX_m469B hD Q₁ vs[k] hP hrc _ _ hfwf ((hfield T_d hT hk').2.toTransFree hD hfwf) with
    ⟨Αn, e, hg, hf, hreb⟩ | hesc
  · refine .inl ⟨Αn, e, hg, hf, fun γ _ => lftDead_or_valid_m329A _ γ, ?_⟩
    intro u f' hu hw T_d' hT' hk''
    cases hT.unique hT'
    exact (hreb u f' hu hw).toSubtype
  · /- round m404B (ESC-WRAP): a forgetting stop with a mutable borrow below it is a
       DEAD-RIGHT-F step; round m438B: a forgetting stop above the site's own reservation along a
       forgettability-transparent path is an ARL-LIFT step; round m469B (R4d): the descent keeps
       the image across crossed reservations (`arlDescX_m469B`), an exposed crossing above the
       site is an activation site strictly above it (refuted, `noActAbove_m469B`); the row is
       read only at the residue -/
    rcases ArlEscX_m469B.split_m469B hP hesc
        (fun P₁ P₂ N A₁ a τ' hQe hP₂ hrN hd hkt hf =>
          hst.noRfAbove_m404B hk hQ hrK hT hk' hP hQe hP₂ hrN hd hkt hf)
        (fun P₀ S hQe hS => hst.noActAbove_m469B hk hQ hrK hT hk' hP hQe hS) with
      ⟨P₁, P₂, R, N, A₁, t₁, ℓ', α₀', α', τ_p_0', τ_p', w', hQe, hrN, hfN, hrule, hreb, hfs, hrY,
        hhard⟩ | ⟨P₁, R, N, A₁, t₁, hQe, hrN, hfN, hrule, hreb, hfs, -⟩ | hres
    · subst hQe
      obtain ⟨Zt, htrig, -, -⟩ := id hst
      have hsafe₁ : Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i
          (Q ++ .field k :: P₁) :=
        Env.crossSafeF_of_outermost_m471B houtS (Y := P₂) (by simp)
      have hsafe₂ := Env.crossSafeF_fspine_m471B hsafe₁ hb
        (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)) hfs
      exact .inr (Env.progress_forgStopG_m438B hpp hdg hk hb hQ hrK hT hk' htrig hcur
        (Value.LoanSpineAlong.append_m438B P₁ (Value.LoanSpineAlong.prefix_m322B hP) hrN
          (Value.FSpine_m404B.loanSpine_m438B R hfs)) hrN hfN hrule hreb hfs hrY hhard
        (by simpa using hsafe₂) hHA)
    · exact .inr (Env.progress_forgSite_m438B hpp hk hb hQ hrK hs hrc hP hst hcur hT hk' hQe hrN hfN
        hrule (fun u v' hu hw => hreb u v' hu hw) hfs
        (Env.crossSafeF_of_outermost_m471B houtS (Y := []) (by simp)) hHA)
    · exact Env.ProgressOpen.residue_TODO
        (.arlDescent_m140D hpp hk hb hQ hrK hs hrc hP hst hnT hcur ⟨T_d, hT, hk', hres⟩)

/-- **The field re-check of a reservation's realization** (round m14, w3; the shared step `hre`
    of `realizeActDeresFold` and `realizeActArlFold`): recomputed from the field's current typing
    by `Value.WellFormed.resRecheck_m14w3` (the field's typing inverted along the structural path
    to the reservation's, a chain of right rules over Subtype-ReservedLoan-Left, rebuilt with the
    realized node `u`, `H`); a Dead-Right crossing is dispatched before (round m139A: the fold
    anchor is `ζ = none`, `hnDR`). The site's typing (and its existential index) is not used.
    Round m163B: through `Value.WellFormed.resRecheckR_m163B`, whose inversion also passes the
    type-level right layers of the field type (`structPathR_inv_m163B`). Round m386B (P2 of
    `reports/bc3-wI-m381.md`): the two escapes of the inversion no longer read the row
    `actRecheckEsc` (deleted): they take the field's own descent (`Env.ProgressOpen.arlDescent_m329A`,
    whose rebuild re-checks ANY node below every target of the activated view, `H`), and its
    stops are the merged row `arlDescent_m140D`, which may give a walk step instead; so the
    conclusion is the re-check or a walk step. New premises: the site `hs` and `hcur` (the
    descent's). -/
theorem Env.ProgressOpen.actRecheck_m14w3 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) {i : Nat} {x : String}
    {root u f' : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {τ : BC.Ty}
    (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hs : Value.SiteAct D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) vs[k] τ Q₁)
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
    {vis : Bool} {τs_l : List BC.Ty}
    (hP : vs[k].LoanSpineAlong false Q₁)
    (hrc : Read vs[k] Q₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (H : ∀ Α' Y, BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) Α'
      (.mutLoan β (latestFuture τ_f τs_l)) Y →
      BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) Α' u.toBC Y)
    (hwP : Write vs[k] Q₁ u f')
    (hnDR : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        vs[k].StructAlong Q₁ →
        ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁))
    (hr : Value.ArlRoute_m14w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
      (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k] none Q₁ α τ_p v_c
      (latestFuture τ_f τs_l))
    (hst : Env.SiteOnTrigger_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i root (Q ++ .field k :: Q₁))
    (hnT : ¬ Env.FoldDRTSafe_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i root)
    (hcur : i < Ω₁.curFrame.bindings.length)
    (houtS : ∀ W₁ Z₁, Q ++ .field k :: Q₁ = W₁ ++ Z₁ → Z₁ ≠ [] →
      ¬ Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W₁)
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
      ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hD : D.WellFormed := (hcons ▸ hc.core.wellFormedAndLive).declsWf
  obtain ⟨-, hwfK⟩ := hc.anchorFacts_m10w3 hb hQ hrK
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := id hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by omega
  /- round m386B: an escape of the inversion takes the descent (merged row `arlDescent_m140D`) -/
  have hdesc : (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
      ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
    rcases Env.ProgressOpen.arlDescent_m329A hpp hdg hk hb hQ hrK hs hrc hP hst hnT hcur houtS hHA
      with
      ⟨Αn, -, -, -, -, hreb⟩ | hstep
    · exact .inl fun T_d hT hk' => hreb u f' (H Αn) hwP T_d hT hk'
    · exact .inr hstep
  have hS : vs[k].StructAlong Q₁ := hr.2.1
  rcases hwfK.resRecheckR_m163B hD hk hS hrc H hT hk' with h | - | h | -
  · refine .inl fun T_d' hT' hk'' => ?_
    cases hT.unique hT'
    exact h f' hwP
  · exact hdesc
  · exact absurd h (hnDR T_d hT hk' hS)
  · exact hdesc

/-- **The field re-check of a de-reservation** (round m157A, W6 of `reports/bc3-wD-m138.md`): on
    the derivation route `Value.ArlRoute_m14w3` by `Env.ProgressOpen.actRecheck_m14w3`; off the
    route along a structural path by the field's own inversion
    (`Value.WellFormed.resRecheck_m14w3`) when it does not escape; otherwise (an escape off the
    route, or a loan-path site, `¬ StructAlong`) from the descent state's rebuild (row
    `arlDescent_m140D`, the same row the off-route activation reads): its rebuild clause holds
    for ANY node whose view is below every target of the activated view at the descent's index,
    and the de-reservation's view is one (`deres_recheckH_m14w3`, the hypothesis `H`). Round
    m386B: the descent (merged row `arlDescent_m140D`) may give a walk step instead, so the
    conclusion is the re-check or a walk step; premise `hcur`. -/
theorem Env.ProgressOpen.deresRecheck_m157A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) {i : Nat} {x : String}
    {root u f' : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {τ : BC.Ty}
    (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hs : Value.SiteAct D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) vs[k] τ Q₁)
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
    {vis : Bool} {τs_l : List BC.Ty}
    (hP : vs[k].LoanSpineAlong false Q₁)
    (hrc : Read vs[k] Q₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (H : ∀ Α' Y, BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) Α'
      (.mutLoan β (latestFuture τ_f τs_l)) Y →
      BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) Α' u.toBC Y)
    (hwP : Write vs[k] Q₁ u f')
    (hnDR : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        vs[k].StructAlong Q₁ →
        ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁))
    (hst : Env.SiteOnTrigger_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i root (Q ++ .field k :: Q₁))
    (hnT : ¬ Env.FoldDRTSafe_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i root)
    (hcur : i < Ω₁.curFrame.bindings.length)
    (houtS : ∀ W₁ Z₁, Q ++ .field k :: Q₁ = W₁ ++ Z₁ → Z₁ ≠ [] →
      ¬ Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W₁)
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
      ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  by_cases hr : Value.ArlRoute_m14w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
      (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k] none Q₁ α τ_p v_c
      (latestFuture τ_f τs_l)
  · exact Env.ProgressOpen.actRecheck_m14w3 hpp hdg hk hb hQ hrK hs hP hrc H hwP hnDR hr hst hnT hcur
      houtS hHA
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hD : D.WellFormed := (hcons ▸ hc.core.wellFormedAndLive).declsWf
  obtain ⟨-, hwfK⟩ := hc.anchorFacts_m10w3 hb hQ hrK
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := id hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by omega
  /- off the route: the descent state's rebuild, for the de-reservation's view -/
  have hdesc : (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
      ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
    rcases Env.ProgressOpen.arlDescent_m329A hpp hdg hk hb hQ hrK hs hrc hP hst hnT hcur houtS hHA
      with
      ⟨Αn, -, -, -, -, hreb⟩ | hstep
    · exact .inl fun T_d hT hk' => hreb u f' (H Αn) hwP T_d hT hk'
    · exact .inr hstep
  by_cases hS : vs[k].StructAlong Q₁
  · rcases hwfK.resRecheck_m14w3 hD hk hS hrc H hT hk' with h | - | h | -
    · refine .inl fun T_d' hT' hk'' => ?_
      cases hT.unique hT'
      exact h f' hwP
    · exact hdesc
    · exact absurd h (hnDR T_d hT hk' hS)
    · exact hdesc
  · exact hdesc

/-- **DEAD-RIGHT-F exists, at a prefix of the site path** (round m17, w3): w1's
    `Env.FoldDeadRightAt.of_deadRightAlong` (`Reorg/FoldDeadRight.lean`, same proof) with the
    written position exposed: the crossing `C` is read at a prefix `P₁` of `P` and the step
    writes the dead borrow there. Used for the walk order of the step
    (`Env.WalkNoSiteAbove`). -/
theorem Env.FoldDeadRightAt.of_deadRightAlongP_m17w3 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)) :
    ∃ out P₁ R, P = P₁ ++ R ∧ Env.FoldDeadRightAtL_m471B D Δ Γ i Ω (Ω.update i out)
      (Q ++ .field k :: P) ∧
      ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
        (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
        Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        Write root (Q ++ .field k :: P₁)
          (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) out := by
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
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQe, hσ₁, hτ₁, hodr, hfB, hcomp, hreb⟩ :=
    BC.SubtypeTF.DeadRightAlong.first_fdr hfwf (hsubBC.toTransFree hD hfwf) hdr
  obtain ⟨P₁, P₂, ℓ, α₀, α', τ_p_0, τ_p', w, rfl, rfl, hrC⟩ := hP.mutBorrow_of_toBC_drr hQe hσ₁
  have hP₁ : vs[k].StructAlong P₁ := Value.StructAlong.prefix_fdr hP hrC
  have hCto : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC = .mutBorrow α τ_p τ_c :=
    (Read.structAt_toBC hrC hP₁).det hσ₁
  -- the node's well-formedness, validity, hidden liveness and anchors
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine P₁ hP₁⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrC⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrC)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) := .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.StructAlong.foldedSpine P₁ hP₁).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  -- the forgettability, at the LLBCα index
  have hret := Value.alphaS_retarget (Γ := Γh) (Α' := ΑK) (f := vs[k]) P₁ hwfk hP₁
    (fun β hβ => .inr ⟨β, hβ, .reflOld rfl⟩)
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh ΑK vs[k] P₁) false
      (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC := hCto ▸ hfB.change_alpha hret
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  -- the target node
  have hwτ₁ := hτ₁.wellFormed hτkwf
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
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (hτ₁.allValid_wvs hτf)
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  -- the new node
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P₁) := by
    unfold Value.WellFormed
    exact ⟨hpc, hodr.1, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrC (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hwP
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
      cases Read.det hy hrC
      rfl
    · exact Value.StructAlong.hardInit_strict P' (hPS ▸ hP₁) hS hy
  exact ⟨out, P₁, _, rfl, ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P₁, f', ℓ, α₀, α', τ_p_0,
    τ_p', w, β, τ'_p, τ'_c, hget, hQ, hrK, hwK, Value.StructAlong.loanSpine P₁ hP₁, hrC, hwP, hhard,
    fun _ => .mutBorrowDeadRight rfl hodr.1 (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre, rfl, .deref :: P₂, by simp⟩, ℓ, α₀, α', τ_p_0, τ_p', w, β,
    τ'_p, τ'_c, hrAll,
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK⟩

/-- **The forgettability of a mutable-borrow type does not depend on the index** (round m239B,
    m234I's "open point, the index"): Forgettable-MutableBorrow reads the index only through
    `filterLe` in its content premise, which is `inside = true`, where the index is inert
    (`BC.Forgettable.change_alpha_inside`); the inversion `BC.Forgettable.mutBorrow_inv` reads the
    premises back from any derivation (Forgettable-Subtype included). -/
theorem BC.Forgettable.mutBorrow_any_alpha_m239B {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α Α' : BC.LftSet} {inside inside' : Bool} {β : Option Lifetime}
    {p c : BC.Ty} (hD : D.WellFormed) (hw : (BC.Ty.mutBorrow β p c).WellFormed D Δ)
    (h : BC.Forgettable D Δ Γ Α inside (.mutBorrow β p c)) :
    BC.Forgettable D Δ Γ Α' inside' (.mutBorrow β p c) := by
  obtain ⟨hsub, hfc⟩ := BC.Forgettable.mutBorrow_inv hD hw h
  exact .mutBorrow rfl hsub hfc.change_alpha_inside

/-- **DEAD-RIGHT-F at a crossing of any level** (round m239B; W3 of `reports/bc3-wI-m234.md`, the
    proof of m234I's `FoldDeadRightNestedStmt_m234I` for the tied crossing
    `BC.SubtypeTF.DeadRightAlongT_m239B`; `Env.FoldDeadRightAt.of_deadRightAlongP_m17w3` is the
    outer level): the first crossing below the level (`BC.SubtypeTF.DeadRightAlong.first_fdr` at
    the level's typing) is a mutable borrow `C` of the field at a structural path; it is rewritten
    into `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some C)`, whose view is the level's target node; the
    level's own rebuild then the tied rebuild above the level re-check the field. The value-level
    Dead-Right premise (`C`'s forgettability at the LLBCα index) is index-free
    (`BC.Forgettable.mutBorrow_any_alpha_m239B`). -/
theorem Env.FoldDeadRightAt.of_deadRightAlongT_m239B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.DeadRightAlongT_m239B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)) :
    ∃ out, Env.FoldDeadRightAtL_m471B D Δ Γ i Ω (Ω.update i out) (Q ++ .field k :: P) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, -, -, -, -, hlen, -, -, hvs, -⟩ := hwfK₀
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  /- the level, and the first crossing below it -/
  obtain ⟨L₁, L₂, σ₁, τ₁, Α₁, hPe, hσL, hsubL, hwτL, hvτL, hrebL, hdrL⟩ := hdr
  have hwσL : σ₁.WellFormed D Δ.toBC := hσL.wellFormed hfwf
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσ₁, hτ₁, hodr, hfB, hcomp, hreb⟩ :=
    BC.SubtypeTF.DeadRightAlong.first_fdr hwσL hsubL hdrL
  have hσall : BC.Ty.StructAt vs[k].toBC (L₁ ++ Q₁) (.mutBorrow α τ_p τ_c) :=
    Ty.StructAt.append_m15w3 hσL hσ₁
  obtain ⟨P₁, P₂, ℓ, α₀, α', τ_p_0, τ_p', w, rfl, hP₁e, hrC⟩ :=
    hP.mutBorrow_of_toBC_drr (Q₂ := Q₂) (by rw [hPe]; simp) hσall
  have hP₁ : vs[k].StructAlong P₁ := Value.StructAlong.prefix_fdr hP hrC
  have hCto : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC = .mutBorrow α τ_p τ_c :=
    (Read.structAt_toBC hrC hP₁).det (hP₁e ▸ hσall)
  -- the node's well-formedness, validity, hidden liveness and anchors
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.StructAlong.foldedSpine P₁ hP₁⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrC⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P₁) (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrC)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) := .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: P₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.StructAlong.foldedSpine P₁ hP₁).var_bot_not_mem.2⟩
  have hancN : (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).AnchorsDead Γh :=
    Read.anchorsDead_of_binding hhw hmem hrAll hbot
  -- the forgettability, at the LLBCα index (index-free for a mutable borrow)
  have hwB : (BC.Ty.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC := hσall.wellFormed hfwf
  have hfB' : BC.Forgettable D Δ.toBC Γh (Value.alphaAt Γh ΑK vs[k] P₁) false
      (Value.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w).toBC :=
    hCto ▸ BC.Forgettable.mutBorrow_any_alpha_m239B hD hwB hfB
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  -- the target node
  have hwτ₁ := hτ₁.wellFormed hwτL
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwτ₁
  obtain ⟨hβv, hτ'pv, hτ'cv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp (hτ₁.allValid_wvs hvτL)
  have hcompT : CompatType D (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w) (.mutBorrow β τ'_p τ'_c) := by
    unfold CompatType
    rw [hCto]
    exact hcomp
  -- the new node
  have hxwf : (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P₁) := by
    unfold Value.WellFormed
    exact ⟨hpc, hodr.1, hwp, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrC (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
    (some (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hwP
  rw [hCto, hP₁e] at hrep
  obtain ⟨m', hr1, hr2⟩ := BC.Ty.ReplaceAt.split_drr hσL hrep
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γh ΑK f'.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk''
    cases hT.unique hT'
    exact (hrebL _ _ hr2 (hreb _ _ hr1 (.refl (by simp [Value.toBC])))).toSubtype
  have hhard : ∀ P' S y, P₁ = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅ := by
    intro P' S y hPS hy
    by_cases hS : S = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrC
      rfl
    · exact Value.StructAlong.hardInit_strict P' (hPS ▸ hP₁) hS hy
  exact ⟨out, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P₁, f', ℓ, α₀, α', τ_p_0,
    τ_p', w, β, τ'_p, τ'_c, hget, hQ, hrK, hwK, Value.StructAlong.loanSpine P₁ hP₁, hrC, hwP, hhard,
    fun _ => .mutBorrowDeadRight rfl hodr.1 (.refl rfl) hforg hpc hcompT, hxwf,
    ⟨BC.LftValidV_ofOpt.mp (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hβv), hτ'pv,
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre, rfl, .deref :: P₂, by simp⟩

/-- A write strictly inside a mutable borrow gives a mutable borrow, never a dead borrow. -/
theorem Write.not_dmb_of_mutBorrow_m17w3 {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
    {τ_p_0 τ_p τ'_p τ''_p τ'_c τ''_c : BC.Ty} {w y : Value} {o : Option Value} {e : PathElem}
    {Z : PathElems} :
    ¬ Write (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (e :: Z) y (.deadMutBorrow β τ'_p τ''_p τ'_c τ''_c o) := by
  intro hw
  cases hw with
  | _ => simp only [reduceCtorEq] at *

/-- **R-REALIZE below a Dead-Right crossing: the walk takes DEAD-RIGHT-F** (round m15, w3): in a
    field of a fold anchor with no fold anchor (`ζ = none`), when the field's typing crosses,
    along the structural site path `Q₁`, a mutable borrow related to the field type only by
    Subtype-MutableBorrow-Dead-Right, the walk rewrites the first such crossing into a dead
    borrow (w1's `Env.FoldDeadRightAt.of_deadRightAlong`, any frame) instead of realizing the
    site below it (whose re-check is FALSE in general, #16), lowering `openMbCount`. Round m17:
    the crossing lies at a prefix of the site path (`Env.FoldDeadRightAt.of_deadRightAlongP_m17w3`).
    Round m136D: the walk order is no longer part of the step, so the site's outermost-ness is no
    longer needed here. Round m386B: the row `deadRightUngated` is site-free (a trigger subject
    `htrig` of the binding, and `hcur`). -/
theorem Env.progress_deadRight_m15w3 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) {i : Nat} {x : String}
    {root : Value} {Q Q₁ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hS : vs[k].StructAlong Q₁) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
      (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁))
    {W : PathElems} (htrig : Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W)
    (hcur : i < Ω₁.curFrame.bindings.length)
    (hsafe : Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i (Q ++ .field k :: Q₁))
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  obtain ⟨out, -, -, -, hfd, -⟩ :=
    Env.FoldDeadRightAt.of_deadRightAlongP_m17w3 (hcons ▸ hc.core.wellFormedAndLive)
      hc.hiddenWf hb hQ hrK hk hS hT hk' hdr
  exact Env.progress_dr_m440B hpp hdg hfd hb htrig hcur hsafe hHA

/-- **A Dead-Right crossing at any level of any fold of the binding: the walk takes
    DEAD-RIGHT-F there** (round m239B; the positive branch of the dispatch's test
    `Env.FoldDeadRightSomewhereT_m239B`, crates KRF and KDRN of `reports/bc3-wI-m236.md`): the
    step exists (`Env.FoldDeadRightAt.of_deadRightAlongT_m239B`); it is a walk step when gated
    (`Env.DrStepGated_m20w3`), the row `deadRightUngated` otherwise (as
    `Env.progress_deadRight_m15w3`, whose statement already did not tie the fold to the site).
    Round m386B (P4 of `reports/bc3-wI-m381.md`, the repair of crate KDR of
    `reports/bc3-wC-m383.md` cp. 2): site-free — a trigger subject of the binding (`htrig`) in
    place of `Env.SiteOnTrigger_m140D`, so the dispatch's no-site branch takes it too. -/
theorem Env.progress_foldDRT_m239B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) {i : Nat} {x : String}
    {root : Value} (hb : Ω₁.bindings[i]? = some (.named x, root)) {W : PathElems}
    (htrig : Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W)
    (hT : Env.FoldDRTSafe_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i root)
    (hcur : i < Ω₁.curFrame.bindings.length) (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q₁, T_d, hTd, hk', hQ, hrK, hS, hdr, hsafe⟩ := hT
  obtain ⟨out, hfd⟩ :=
    Env.FoldDeadRightAt.of_deadRightAlongT_m239B (hcons ▸ hc.core.wellFormedAndLive)
      hc.hiddenWf hb hQ hrK hk hS hTd hk' hdr
  exact Env.progress_dr_m440B hpp hdg hfd hb htrig hcur hsafe hHA

/-- A fold read along a `⊥`-free path of a binding has no fold anchor (`hidden_wf`, through
    `Value.AnchorsHidden`; round m139A, port of `Env.HiddenWf.foldAnchor_none_m138D`,
    `Tests/M138DCScratch.lean`). So every fold a walk step anchors at (on a folded spine) has
    `ζ = none`: the former row `Env.ProgressOpen.deadRightAnchored` (`ζ ≠ none`) was vacuous. -/
theorem Env.HiddenWf.foldAnchor_none_m139A {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {p : BC.Binder × Value} (hp : p ∈ Ω.bindings) {Q : PathElems} {T : String} {n : Nat}
    {c : Bool} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hr : Read p.2 Q (.adt T n c h τs vs ηs ζ φ))
    (hQ : PathElem.bot ∉ Q) : ζ = none :=
  (hr.anchorsHidden hQ (hhw.2.2.2 p.1 p.2 hp)).1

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

/-- **The self-typed VML at a RightForget site below a forgetting stop** (round m438B, RF-DESC (c)):
    at a RightForget node `N` read at `Q₁ = P₁ ++ R` below a forgetting stop `N'` (read at `P₁`)
    whose forgettability reaches `N` inside an indirection (`Value.ForgIn_m438B`), with a
    `StructAtD` image `mut_loan(ρ', τ')` of the declared field type at `Q₁`, `ρ'` live: the
    self-typed `VML(ρ', ρ', N, toBC N, [])` (killed typing by Refl) is forgettable inside and
    compatible with `N`, so the stop's rule re-types the rewritten stop node and its rebuild
    re-checks the field. The data the RightForget branch of `Env.progress_of_siteRA_m7w3` turns
    into a VML walk step. -/
theorem Env.SimInvariantCore.rfSiteVml_m438B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Qf : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hQf : root.FoldedSpineAlong Qf)
    (hrK : Read root Qf (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {Q₁ : PathElems} {N : Value} (hP : vs[k].LoanSpineAlong false Q₁) (hrN : Read vs[k] Q₁ N)
    (hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Qf) vs[k] Q₁) true N)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {P₁ R : PathElems} {N' : Value} {A₁ : BC.LftSet} {t₁ : BC.Ty} (hQe : Q₁ = P₁ ++ R)
    (hrN' : Read vs[k] P₁ N')
    (hrule : ∀ N'' : Value, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) A₁ false N''.toBC →
      BC.Compat D N''.toBC N'.toBC → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) A₁ N''.toBC t₁)
    (hreb : ∀ u v', BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) A₁ u.toBC t₁ → Write vs[k] P₁ u v' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Qf) v'.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hfs : N'.FSpine_m404B R)
    (hfin : Value.ForgIn_m438B D Δ.toBC (Env.hctx Γ Ω) N' R N A₁)
    {ρ' : Lifetime} {τ' : BC.Ty} (hρ' : BC.LftLive (Env.hctx Γ Ω) ρ')
    (hS : Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q₁
      (.mutLoan (BC.LftVar.ofOpt (some ρ')) τ')) :
    ∃ (ρ'' : Lifetime) (τ_N : BC.Ty) (f' : Value),
      Write vs[k] Q₁ (.virtualMutLoan ρ'' ρ'' N τ_N []) f' ∧
      BC.LftLive (Env.hctx Γ Ω) ρ'' ∧
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          ∃ τ', Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
            Q₁ (.mutLoan (some (.free ρ'')) τ')) ∧
      BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ''))
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Qf) vs[k] Q₁)
        N.toBC τ_N ∧
      τ_N.ValidLifetimes (Env.hctx Γ Ω) ∧
      (Value.virtualMutLoan ρ'' ρ'' N τ_N []).WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Qf) vs[k] Q₁) ∧
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt none)
            (Value.alphaAt (Env.hctx Γ Ω) ∅ root Qf) f'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨Α', hfM, hrebF⟩ := hfin
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.virtualMutLoan ρ' ρ' N N.toBC [])
  obtain ⟨hτal, hbwf⟩ := hc.vmlSelf_m404B hk ρ' hb hQf hrK hP hrN hforg
  refine ⟨ρ', N.toBC, f', hwP, hρ', fun T_d₂ hT₂ _ => ?_, .refl, hτal, hbwf,
    fun T_d₂ hT₂ _ => ?_⟩
  · cases hT.unique hT₂
    exact ⟨τ', by simpa [BC.LftVar.ofOpt] using hS⟩
  · cases hT.unique hT₂
    subst hQe
    obtain ⟨N₁, N'', hrN₁, hwN, hwP₁⟩ := Write.split hwP
    cases Read.det hrN₁ hrN'
    obtain ⟨N₂, hrN₂, hrNR⟩ := Read.split hrN
    cases Read.det hrN₂ hrN'
    have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
    have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQf
    have hN'wf : N'.toBC.WellFormed D Δ.toBC := by
      have hKspineN : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
          (.field k :: P₁) :=
        ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _
          (Value.LoanSpineAlong.prefix_m322B hP)⟩
      exact ((Value.WellFormed.read_at_spine
        (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN'⟩) hwfK
        hKspineN).weak hD).toBCWF
    have hv : (Value.virtualMutLoan ρ' ρ' N N.toBC []).toBC =
        .mutLoan (BC.LftVar.ofOpt (some ρ')) N.toBC := by
      simp [Value.toBC, latestFuture]
    have hfv : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true
        (Value.virtualMutLoan ρ' ρ' N N.toBC []).toBC := by
      rw [hv]
      exact .mutLoan (β := some ρ') (by simp) hfM (.inl rfl)
    have hcv : BC.Compat D (Value.virtualMutLoan ρ' ρ' N N.toBC []).toBC N.toBC := by
      rw [hv]
      exact .mutLoan (α := some ρ') (by simp) .refl
    exact (hreb N'' f' (hrule N'' (hrebF _ N'' hfv hwN)
      (BC.Compat.fspine_m404B R N' N hfs hrNR hN'wf _ N'' hwN hcv)) hwP₁).toSubtype

/-- **A realizable RightForget or activation site makes progress** (round m7; round m8; round
    m136D, `reports/bc3-wD-m135.md` plan P2): the outermost realizable site
    (`Value.RealizableSiteRA_m135D`, named binding, fold-field anchor, loan-spine path, a
    RightForget node with `0 < walkNodes`) on the path is realized — a RightForget site by a VML
    (`Env.PostWalkStepW.of_vml_m10w3`, the route case `Env.SimInvariantCore.vmlRoute_m16w3`, off
    the route `realizeRFFold`), an activation site by a de-reservation when the guard's index is
    empty (`Env.PostWalkStepW.of_deres_m9w3`, the guard by
    `Env.SimInvariantCore.guardOfCore_m136D`), by an ARL wrap otherwise
    (`Env.PostWalkStepW.of_arl_m10w3`); a Dead-Right crossing above the site is rewritten first
    (`Env.progress_deadRight_m15w3`; round m139A: the former anchored case, row
    `deadRightAnchored`, is vacuous — `ζ = none` at every fold on a folded spine of a binding,
    `Env.HiddenWf.foldAnchor_none_m139A`, substituted at the start; the VML leaf condition of the
    route case is the guarded one: a theorem at a hidden `ρ`, at a current-frame anchor and at a
    visible outer anchor, `Env.rfRoute_outerVisible_m139A`, the row `realizeRFRoute` otherwise).
    Before round m136D the dispatch
    ranged over every pending site of every binding and owed the rows `realizeRF`,
    `realizeActDeres`, `realizeActArl` at sites no walk leaf can realize (anonymous bindings,
    activated-content anchors, non-spine paths, `⊥` / VML nodes): false at instances the walk
    itself creates (`reports/m135D-part-A.md`); they are deleted. Round m141A (W3b): the site
    comes as `Env.SiteOnTrigger_m140D` (on the path of a trigger subject, outermost there),
    threaded to every row the dispatch calls. Round m141A (W4c): an activation site OFF the
    derivation route (`¬ Value.ArlRoute_m14w3`) is realized by an ARL-LIFT step
    (`Env.progress_arlLift_m140D`, third disjunct of `Env.PostWalkStep`) from the descent state
    (row `arlDescent_m140D`, replacing `arlIndex_m135D`); the on-route branch is unchanged.
    Round m208A (m206C's `Env.ProgressOfSiteRA_m206C`, proved): one more premise `hnb`, the
    dispatch's branch condition (the site is not deep below a `⊥` of an outer binding), threaded
    through `Env.ProgressOpen.leafShared_m136D` at the three realizing leaves (VML, de-reservation,
    ARL wrap) and the ARL-LIFT step (`Env.progress_arlLift_m140D`).
    Round m239B (repair of crates KRF and KDRN, `reports/bc3-wI-m236.md`): after the outer-level
    test at the site's own anchor, a second test `Env.FoldDeadRightSomewhereT_m239B` — a Dead-Right
    crossing tied to the derivation at ANY level (KDRN: below a Subtype-Cons-Adt) of a field of ANY
    fold of the binding (KRF: the visible fold above the site's anchor). Positive: DEAD-RIGHT-F there
    (`Env.progress_foldDRT_m239B`, proved; gated or row `deadRightUngated`). Negative: the rows
    `realizeRFRoute`, `realizeRFFold`, `arlDescent_m140D`, `actRecheckEsc` take the negation.
    Round m386B (P1–P2 of `reports/bc3-wI-m381.md`): every read is at `hcur`, so the guarded VML
    leaf clauses (`hleaf`, `hencl`, `hvn`: outer frames only) are vacuous and the row
    `realizeRFRoute` is deleted; `leafShared_m136D` takes `hcur`; the re-checks
    (`deresRecheck_m157A`, `actRecheck_m14w3`) and the off-route descent may return a walk step
    (the merged row `arlDescent_m140D`), which is then the progress. -/
theorem Env.progress_of_siteRA_m7w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
    (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) {i : Nat} {x : String}
    {root : Value} {Qs : PathElems} (hb : Ω₁.bindings[i]? = some (.named x, root))
    (hst : Env.SiteOnTrigger_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i root Qs)
    (hnb : ¬ (Ω₁.curFrame.bindings.length ≤ i ∧ root.BelowBotD D Qs))
    (hcur : i < Ω₁.curFrame.bindings.length)
    (houtS : ∀ W₁ Z₁, Qs = W₁ ++ Z₁ → Z₁ ≠ [] →
      ¬ Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W₁)
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  classical
  obtain ⟨Zt, htrig, hsite, -⟩ := id hst
  obtain ⟨Qf, Q₁, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, hk, τ, rfl, -, hQf, hrK, hP, hcase⟩ :=
    id hsite
  have hni : ¬ Ω₁.curFrame.bindings.length ≤ i := Nat.not_le.mpr hcur
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hD : D.WellFormed := (hcons ▸ hc.core.wellFormedAndLive).declsWf
  /- round m139A (`reports/m138D-part-C.md` C1): a fold on a folded spine of a binding has no fold
     anchor (`hidden_wf`) -/
  obtain rfl : ζ = none := hc.hiddenWf.foldAnchor_none_m139A (p := (.named x, root))
    (List.mem_of_getElem? hb) hrK hQf.var_bot_not_mem.2
  obtain ⟨hvl, hwfK⟩ := hc.anchorFacts_m10w3 hb hQf hrK
  have hlu := Env.WalkPathUnburied_m298B.of_siteOnTrigger (E := True) hst hb hnb
  /- round m471B: the site path is a prefix of the outermost trigger: every step realized at it
     crosses no failing subject of the trigger cover -/
  have hsafeS : Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i (Qf ++ .field k :: Q₁) :=
    Env.crossSafeF_of_outermost_m471B houtS (Y := []) (by simp)
  by_cases hDR : ∃ (T_d : BC.TypeDecl) (hT : D.HasTypeDecl T T_d)
      (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      vs[k].StructAlong Q₁ ∧
      BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf) vs[k].toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁)
  · obtain ⟨T_d, hT, hk', hS, hdr⟩ := hDR
    exact Env.progress_deadRight_m15w3 hpp hdg hb hQf hrK hk hS hT hk' hdr htrig hcur hsafeS hHA
  have hnDR : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        vs[k].StructAlong Q₁ →
        ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf) vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁) :=
    fun T_d hT hk' hS hdr => hDR ⟨T_d, hT, hk', hS, hdr⟩
  /- round m239B (crates KRF, KDRN of `reports/bc3-wI-m236.md`): a Dead-Right crossing at any
     level of a field of ANY fold of the binding is rewritten first -/
  by_cases hT : Env.FoldDRTSafe_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i root
  · exact Env.progress_foldDRT_m239B hpp hdg hb htrig hT hcur hHA
  rcases hcase with ⟨N, ρ, σ, τQ, ΑQ, h₁, hrN, hN, h₃, h₄, h₅, h₆⟩ | hs'
  · have hforg := hc.forgettableAt_m11w3 hk hb hQf hrK hP hrN h₅
    by_cases hr : Value.RfRoute_m16w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf) vs[k] none Q₁
        T n αs τs ηs k ρ N
    · obtain ⟨-, hS, τ_N, hτ, hkf⟩ := hr
      obtain ⟨f', hwP⟩ := read_write_exists hrN (.virtualMutLoan ρ ρ N τ_N [])
      obtain ⟨out, hwK⟩ := read_write_exists hrK
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
      obtain ⟨hkill, hτal, hbwf, hre, hsd⟩ :=
        hc.vmlRoute_m16w3 hk hb hQf hrK hS hrN hτ hkf
          (fun T_d hT hk' hdr => hDR ⟨T_d, hT, hk', hS, hdr⟩) hforg hwP
      have hwfK' := hc.foldWfAfter_m12w3 hk hb hQf hrK hP hrN hwP
        (fun _ => .virtualMutLoanRight rfl rfl h₃ (.refl rfl) hforg hkill trivial) hbwf hre
      by_cases hstp : ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)

          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁

      · exact hstp

      obtain ⟨hbad, hspine, hunb⟩ := Env.ProgressOpen.leafShared_m136D hpp hk hb hQf hrK hP hrN hwP hwK hst
        hcur hstp
      have hcr := Value.WalkCrossTracked.of_bad_m22w3 hD hk hwfK' hbad
      /- round m386B: the guarded VML leaf clauses (outer frames only) are vacuous at `hcur` (the
         former row `realizeRFRoute` is deleted) -/
      obtain ⟨hW, hlt⟩ := Env.PostWalkStepW.of_vml_m10w3 hk hb hcur hQf hrK hvl hwfK hP hrN
        hwP hsd h₃ hforg hkill hτal hwfK' hcr (fun hi => absurd hi hni) (fun hi _ => absurd hi hni)
        hspine hunb hlu (fun hi => absurd hi hni) hwK hN
      exact ⟨_, Env.OrdStep_m466B.of_fieldLeaf_m471B hk (.inl hW) hb hQf hrK hwK hP hrN hwP
        (Value.subjBackR_block_m471B (fun _ => by simp [Value.PinBlocks])
          (fun _ _ _ _ _ _ he => by cases he))
        (hcr.hx_m471B fun _ _ _ _ _ _ he => by cases he) hsafeS (hHA _ (.inl hW)).1
        (hHA _ (.inl hW)).2, hlt⟩
    · /- off the route: the row `realizeRFFold` gives some VML realization with the field's
         re-check; the rewritten fold's well-formedness follows (round m157A) -/
      /- round m404B (RF-DESC): the field's own descent to `N` (B-ST, `wdesc_m404B`) gives the
         self-typed VML when the node's typing reaches a live mutable-loan layer with an exact
         image (`RfLeafX_m404B`), a DEAD-RIGHT-F at a forgetting stop above (ESC-WRAP); the row
         is read only at the residue `RfDescRes_m404B` -/
      obtain ⟨T_d, hT', -, -, -, -, -, -, hlen, -⟩ := id hwfK
      simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
      have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by omega
      obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
      have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
      have key : (∃ (ρ' : Lifetime) (τ_N : BC.Ty) (f' : Value),
          Write vs[k] Q₁ (.virtualMutLoan ρ' ρ' N τ_N []) f' ∧
          BC.LftLive (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ρ' ∧
          (∀ T_d, D.HasTypeDecl T T_d →
            ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
              ∃ τ', Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
                Q₁ (.mutLoan (some (.free ρ')) τ')) ∧
          BC.Subtype D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt (some ρ'))
            (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
              (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf) vs[k] Q₁)
            N.toBC τ_N ∧
          τ_N.ValidLifetimes (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∧
          (Value.virtualMutLoan ρ' ρ' N τ_N []).WellFormed D Δ
            (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
            (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
              (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf) vs[k] Q₁) ∧
          (∀ T_d, D.HasTypeDecl T T_d →
            ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
              BC.Subtype D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt none)
                (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf) f'.toBC
                (T_d.fieldTypesExists n αs τs (ηs.map some))[k])) ∨
          ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
            (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
        have hrow : RfDescRes_m469B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) vs[k] Q₁
            (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf)
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k] N → _ := fun hres =>
          Env.ProgressOpen.residue_TODO (.realizeRFFold hpp hk hb hQf hrK
            ⟨σ, τQ, ΑQ, h₁, hrN, h₃, h₄, h₅, h₆⟩ hP hr hst hT hcur ⟨T_d, hT', hk', hres⟩)
        rcases wdescX_m469B hD Q₁ vs[k] hP _ _ hfwf ((hfield T_d hT' hk').2.toTransFree hD hfwf)
          with ⟨N₀, t', A', hrN₀, hsN, hi, hreb⟩ |
            ⟨P₁, e, P₂, N₁, A₁, t₁, hQe, hrN₁, hsN, hi, hreb, hrule⟩
        · cases Read.det hrN₀ hrN
          /- round m469B: an exposed crossing above the node is an activation site strictly above
             the RightForget site (refuted); a reserved type in the image is the residue (d) -/
          rcases hi with ⟨hI, hrf⟩ | hcx | hrt
          · by_cases hX : RfLeafX_m404B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) vs[k]
                (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q₁ N A' t'
            · obtain ⟨ρ', τ'', A'', hρ', hS, hleaf, hreb'⟩ := hX
              obtain ⟨f', hwP⟩ := read_write_exists hrN (.virtualMutLoan ρ' ρ' N N.toBC [])
              obtain ⟨hτal, hbwf⟩ := hc.vmlSelf_m404B hk ρ' hb hQf hrK hP hrN hforg
              refine .inl ⟨ρ', N.toBC, f', hwP, hρ', fun T_d₂ hT₂ _ => ?_, .refl, hτal, hbwf,
                fun T_d₂ hT₂ _ => ?_⟩
              · cases hT'.unique hT₂
                exact ⟨τ'', by simpa [BC.LftVar.ofOpt] using hS⟩
              · cases hT'.unique hT₂
                have hv : (Value.virtualMutLoan ρ' ρ' N N.toBC []).toBC =
                    .mutLoan (BC.LftVar.ofOpt (some ρ')) N.toBC := by
                  simp [Value.toBC, latestFuture]
                exact (hreb _ f' (hreb' _ (hv ▸ hleaf)) hwP).toSubtype
            · exact .inl (hrow (.inl ⟨t', A', hsN, hI, hrf, hreb, hX⟩))
          · rcases hcx.site_m469B with ⟨P₀, P₁', hQe, hsa⟩ | hrt'
            · exact absurd hsa (hst.noActAbove_m469B hk hQf hrK hT' hk' hP hQe (by simp))
            · exact .inl (hrow (.inr (.inr (.inr (by simpa using hrt'.img_m469B [])))))
          · exact .inl (hrow (.inr (.inr (.inr (by simpa using hrt.img_m469B [])))))
        · subst hQe
          rcases ArlEscX_m469B.splitStop_m469B hP hrN₁ hsN hi hreb hrule
              (fun P₁' P₂' N' A₁' a τ' hQe' hP₂' hrN' hd hkt hf =>
                hst.noRfAbove_m404B hk hQf hrK hT' hk' hP hQe' hP₂' hrN' hd hkt hf)
              (fun P₀ S hQe' hS => hst.noActAbove_m469B hk hQf hrK hT' hk' hP hQe' hS) with
            ⟨P₁', P₂', R₁, N', A₁', t₁', ℓ', α₀', α', τ_p_0', τ_p', w', hQe', hrN', hfN, hrule',
              hreb', hfs, hrY, hhard⟩ | hsite | ⟨hne, -⟩ | hC | hRT
          · rw [hQe'] at hP
            obtain ⟨Zt, htrig, -, -⟩ := id hst
            have hsafe₁ : Env.CrossSafeF_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i
                (Qf ++ .field k :: P₁') := by
              rw [hQe'] at hsafeS
              exact Env.CrossSafeF_m471B.prefix (Y := P₂') (by simpa using hsafeS)
            have hsafe₂ := Env.crossSafeF_fspine_m471B hsafe₁ hb
              (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN')) hfs
            exact .inr (Env.progress_forgStopG_m438B hpp hdg hk hb hQf hrK hT' hk' htrig hcur
              (Value.LoanSpineAlong.append_m438B P₁' (Value.LoanSpineAlong.prefix_m322B hP) hrN'
                (Value.FSpine_m404B.loanSpine_m438B R₁ hfs)) hrN' hfN hrule' hreb' hfs hrY hhard
              (by simpa using hsafe₂) hHA)
          · /- round m438B: a forgetting stop whose transparent path reaches the RightForget node,
               no DEAD-RIGHT-F below it: the self-typed VML at a live mutable-loan image when the
               stop's forgettability reaches the node inside an indirection -/
            obtain ⟨P₁', R, N', A₁', t₁', hQe', hrN', hfN', hrule', hreb', hfs', hnMB⟩ := hsite
            by_cases hfin : Value.ForgIn_m438B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) N' R N
                A₁'
            · by_cases him : ∃ (ρ' : Lifetime) (τ' : BC.Ty),
                  BC.LftLive (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ρ' ∧
                  Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
                    (P₁ ++ e :: P₂) (.mutLoan (BC.LftVar.ofOpt (some ρ')) τ')
              · obtain ⟨ρ', τ', hρ', hS⟩ := him
                exact .inl (hc.rfSiteVml_m438B hk hb hQf hrK hP hrN hforg hT' hk' hQe' hrN' hrule'
                  hreb' hfs' hfin hρ' hS)
              · exact .inl (hrow (.inr (.inr (.inl ⟨P₁', R, N', A₁', t₁', hQe', hrN', hfN', hrule',
                  hreb', hfs', hnMB, .inr him⟩))))
            · exact .inl (hrow (.inr (.inr (.inl ⟨P₁', R, N', A₁', t₁', hQe', hrN', hfN', hrule',
                hreb', hfs', hnMB, .inl hfin⟩))))
          · exact absurd hne (by simp)
          · exact .inl (hrow (.inr (.inl hC)))
          · exact .inl (hrow (.inr (.inr (.inr hRT))))
      obtain ⟨ρ', τ_N, f', hwP, h₃', hsd, hkill, hτal, hbwf, hre⟩ | hstep := key
      swap
      · exact hstep
      obtain ⟨out, hwK⟩ := read_write_exists hrK
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
      by_cases hstp : ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)

          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁

      · exact hstp

      obtain ⟨hbad, hspine, hunb⟩ := Env.ProgressOpen.leafShared_m136D hpp hk hb hQf hrK hP hrN hwP hwK hst
        hcur hstp
      have hwfK' := hc.foldWfAfter_m12w3 hk hb hQf hrK hP hrN hwP
        (fun _ => .virtualMutLoanRight rfl rfl h₃' (.refl rfl) hforg hkill trivial) hbwf hre
      have hcr := Value.WalkCrossTracked.of_bad_m22w3 hD hk hwfK' hbad
      /- round m386B: the guarded VML leaf clauses (outer frames only) are vacuous at `hcur` -/
      obtain ⟨hW, hlt⟩ := Env.PostWalkStepW.of_vml_m10w3 hk hb hcur hQf hrK hvl hwfK hP hrN
        hwP hsd h₃' hforg hkill hτal hwfK' hcr (fun hi => absurd hi hni) (fun hi _ => absurd hi hni)
        hspine hunb hlu (fun hi => absurd hi hni) hwK hN
      exact ⟨_, Env.OrdStep_m466B.of_fieldLeaf_m471B hk (.inl hW) hb hQf hrK hwK hP hrN hwP
        (Value.subjBackR_block_m471B (fun _ => by simp [Value.PinBlocks])
          (fun _ _ _ _ _ _ he => by cases he))
        (hcr.hx_m471B fun _ _ _ _ _ _ he => by cases he) hsafeS (hHA _ (.inl hW)).1
        (hHA _ (.inl hW)).2, hlt⟩
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e, ΑQ, -, hrc, hsv, hfv, -⟩ := id hs'
  by_cases hfl : BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α ΑQ = ∅
  · obtain ⟨f', hwP⟩ := read_write_exists hrc
      (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l)
    obtain ⟨out, hwK⟩ := read_write_exists hrK
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
    by_cases hstp : ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)

        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁

    · exact hstp

    obtain ⟨hbad, hspine, hunb⟩ := Env.ProgressOpen.leafShared_m136D hpp hk hb hQf hrK hP hrc hwP hwK hst
      hcur hstp
    obtain ⟨hwm, hcl, -⟩ := hc.guardOfCore_m136D hk hb hQf hrK hP hrc hsv
    /- round m386B: the re-check, or a walk step from the merged row `arlDescent_m140D` -/
    obtain hre | hstep := Env.ProgressOpen.deresRecheck_m157A hpp hdg hk hb hQf hrK hs' hP hrc
      (hc.deresRecheckH_m14w3 hk hb hQf hrK hP hrc) hwP hnDR hst hT hcur houtS hHA
    swap
    · exact hstep
    obtain ⟨hsub, hxwf⟩ := hc.deresSubtype_m11w3 hk hb hQf hrK hP hrc (hfl ▸ hsv) hwm hcl hfv
    have hwfK' := hc.foldWfAfter_m12w3 hk hb hQf hrK hP hrc hwP hsub hxwf hre
    have hcr := Value.WalkCrossTracked.of_bad_m22w3 hD hk hwfK' hbad
    obtain ⟨hW, hlt⟩ := Env.PostWalkStepW.of_deres_m9w3 hk hb hcur hQf hrK hvl hwfK hP hrc hwP
      (fun Λ _ => hsub Λ) hwfK' hcr hspine hunb hlu hwK
    exact ⟨_, Env.OrdStep_m466B.of_fieldLeaf_m471B hk (.inl hW) hb hQf hrK hwK hP hrc hwP
      (Value.subjBackR_block_m471B (fun _ => by simp [Value.PinBlocks])
        (fun _ _ _ _ _ _ he => by cases he))
      (hcr.hx_m471B fun _ _ _ _ _ _ he => by cases he) hsafeS (hHA _ (.inl hW)).1
      (hHA _ (.inl hW)).2, hlt⟩
  obtain ⟨hvp, hvL, hβ⟩ := hc.resValid_m14w3 hk hb hrK hrc
  by_cases hr : Value.ArlRoute_m14w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
      (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf) vs[k] none Q₁ α
      τ_p v_c (latestFuture τ_f τs_l)
  swap
  · /- round m141A (W4c): off the derivation route, the descent state (row `arlDescent_m140D`)
       and an ARL-LIFT step -/
    obtain hdesc | hstep := Env.ProgressOpen.arlDescent_m329A hpp hdg hk hb hQf hrK hs' hrc hP hst hT
      hcur houtS hHA
    swap
    · exact hstep
    by_cases hstp : ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁
    · exact hstp
    obtain ⟨Ω₂, hAL, hlt, hkeep⟩ := Env.progress_arlLift_m140D hpp hk hb hcur hQf hrK hP hrc hst hnb
      hdesc hstp hsafeS hHA
    exact ⟨Ω₂, ⟨.inr (.inr (.inl hAL)), hkeep⟩, hlt⟩
  obtain ⟨e', hcont, hfv', hcomp, hpe, hwe, hve⟩ : ∃ e',
      BC.Subtype D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
            (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf) vs[k] Q₁))
        v_c.toBC e' ∧
      BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ false
        (.mutBorrow none τ_p e') ∧
      BC.Compat D e' (latestFuture τ_f τs_l) ∧ BC.Compat D τ_p e' ∧
      e'.WellFormed D Δ.toBC ∧
      e'.ValidLifetimes (Env.hctx (Γ.endLifetimes Alpha) Ω₁) := by
    obtain ⟨-, hS, e₀, hd⟩ := hr
    obtain ⟨hcont, -⟩ := hc.arlRoute_m14w3 hk hb hQf hrK hS hrc hd
    exact hc.guardNormalize_m136D hk hb hQf hrK hP hrc
      (fun β hβ => .inr (BC.LftSet.mem_filterLe.mp hβ).1) hcont hd.2.2.2.2
  obtain ⟨hsub, hxwf, hwp⟩ := hc.arlLeaf_m13w3 hk hb hQf hrK hP hrc hcont hfv' hcomp hpe hwe
  obtain ⟨f', hwP⟩ := read_write_exists hrc (.activatedResLoan none τ_p e' β
    (latestFuture τ_f τs_l) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  /- round m386B: the re-check, or a walk step from the merged row `arlDescent_m140D` -/
  obtain hreF | hstep := Env.ProgressOpen.actRecheck_m14w3 hpp hdg hk hb hQf hrK hs' hP hrc
    (arl_recheckH_m14w3 hpe hcomp (BC.Forgettable.mono (BC.Ctx.Le.kill_self _ none) hfv') hwp)
    hwP hnDR hr hst hT hcur houtS hHA
  swap
  · exact hstep
  have hwfK' := hc.foldWfAfter_m12w3 hk hb hQf hrK hP hrc hwP hsub hxwf hreF
  by_cases hstp : ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)

      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁

  · exact hstp

  obtain ⟨hbad, hspine, hunb⟩ := Env.ProgressOpen.leafShared_m136D hpp hk hb hQf hrK hP hrc hwP hwK hst
      hcur hstp
  have hcr := Value.WalkCrossTracked.of_bad_m22w3 hD hk hwfK' hbad
  obtain ⟨hW, hlt⟩ := Env.PostWalkStepW.of_arl_m10w3 hk hb hcur hQf hrK hvl hwfK hP hrc hwP
    (fun Λ _ => hsub Λ) ⟨.inl rfl, hβ, hvp, hve, hvL⟩ hwfK' trivial hcr hspine hunb hlu hwK
  exact ⟨_, Env.OrdStep_m466B.of_fieldLeaf_m471B hk (.inl hW) hb hQf hrK hwK hP hrc hwP
    (Value.subjBackR_shrWrapArl_m471B (Pc := []) [])
    (hcr.hx_m471B fun _ _ _ _ _ _ he => by cases he) hsafeS (hHA _ (.inl hW)).1
    (hHA _ (.inl hW)).2, hlt⟩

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

/-- **A Dead-Right crossing of a fold field's typing at its outer level, at a safe location, is a
    safe tied one** (round m471B; `Env.foldDRT_of_outer_m409B` with the location's safety). -/
theorem Env.foldDRTSafe_of_outer_m471B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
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
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R))
    (hsafe : Env.CrossSafeF_m471B D Δ Γ Ω i (Q ++ .field k :: R)) :
    Env.FoldDRTSafe_m471B D Δ Γ Ω i root := by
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
    ⟨[], PathElems.toBCS R, vs[k].toBC, _, Value.alphaAt Γh ∅ root Q, rfl, .nil,
      hsubBC.toTransFree hD hfwf, hFwf, hFval, fun w' σ' hrep hw' => ?_, hdr⟩, hsafe⟩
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
    (hdn : Env.TrigDeadNode_m409B D (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root W) : False := by
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω₁ := hcons ▸ hc.core.wellFormedAndLive
  have hhw := hc.hiddenWf
  have hD : D.WellFormed := hwfL.declsWf
  set Γh := Env.hctx (Γ.endLifetimes Alpha) Ω₁
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, T_d, F, β, P, C, rfl, hQ, hrK, hTd, hF, hα, hR,
    hst, hβ⟩ := hdn
  have hmem : (BC.Binder.named x, root) ∈ Ω₁.bindings := List.mem_of_getElem? hb
  have hl : Ω₁.lookup i = some root := by simp [Env.lookup, hb]
  have hwfR := hwfL.bindingsWf _ hmem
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
      BC.SubtypeTF.DeadRightAlong D Δ.toBC Γh ∅ vs[k].toBC F (PathElems.toBCS R') →
      Env.FoldDeadRightSomewhereT_m239B D Δ Γh root := by
    intro R' hR' hdr
    rw [← hFe] at hdr
    exact Env.foldDRT_of_outer_m409B hwfL hb hk hQ hrK hTd hk' hR' (by rw [hα]; exact hdr)
  rw [hα] at hsubTF
  rcases Value.deadNode_R_or_DR_m409B (hFe ▸ hgF) hfwf (hFe ▸ hsubTF) hR hrM
      (hFe ▸ hst) hβ with hR' | hdr | hdr
  · exact hnt hR'
  · have hRd : vs[k].StructAlong (R ++ [.deref]) :=
      Value.StructAlong.append hrM hR (by simp [Value.StructAlong])
    refine hnT (hT (R ++ [.deref]) hRd ?_)
    rw [PathElems.toBCS_append_m409B]
    exact hFe ▸ hdr
  · exact hnT (hT R hR (hFe ▸ hdr))

/-- **The forgotten-above case makes progress** (round m409B): at a current-frame trigger `M` whose
    fold field's declared type reads `⊥(τ_b)` at a structural prefix `R₀` of `M`'s path in the field
    (`Env.TrigBotAbove_m409B`), the field's typing inverted along `R₀` (`BC.SubtypeTF.structPath_inv`)
    reaches the `⊥` (a node judgement strictly above is impossible: the type is structural down to
    `R₀`; a Dead-Right crossing above is the tied class `hnT`); there the node `N` satisfies
    Subtype-Bot's premises (`BC.SubtypeTF.bot_premises`), the first mutable borrow below `N` on the
    way to `M` (`M` itself at the latest) is reached by a forgettability-transparent path, and the
    structural path is hard-free: ESC-WRAP's DEAD-RIGHT-F (`Env.progress_forgStop_m404B`). -/
theorem Env.progress_trigBotAbove_m409B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) {i : Nat} {x : String}
    {root : Value} (hb : Ω₁.bindings[i]? = some (.named x, root)) {W : PathElems}
    (htrig : Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W)
    (hcur : i < Ω₁.curFrame.bindings.length) {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω₁ ⟨i, W⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hnT : ¬ Env.FoldDRTSafe_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i root)
    (hB : Env.TrigBotAbove_m409B D (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root W)
    (hout : ∀ W₁ Z₁, W = W₁ ++ Z₁ → Z₁ ≠ [] →
      ¬ Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W₁)
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω₁ := hcons ▸ hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  set Γh' := Env.hctx (Γ.endLifetimes Alpha) Ω₁
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R₀, R', T_d, F, τ_b, rfl, hQ, hrK, hTd, hF, hα,
    hR, hst⟩ := hB
  have hmem : (BC.Binder.named x, root) ∈ Ω₁.bindings := List.mem_of_getElem? hb
  have hl : Ω₁.lookup i = some root := by simp [Env.lookup, hb]
  /- the field's typing, at the empty index -/
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem) hQ
  obtain ⟨T_d', hT', -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  cases hTd.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  obtain ⟨hkF, hFe⟩ := List.getElem?_eq_some_iff.mp hF
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hsubBC : BC.Subtype D Δ.toBC Γh' (Value.alphaAt Γh' ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk'
  have hsubTF := hsubBC.toTransFree hD hfwf
  /- the trigger, read in the field, and the node `N` at `R₀` -/
  have hrW : Read root (Q ++ .field k :: (R₀ ++ R')) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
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
  obtain ⟨N, hrN, hNM⟩ := Read.split hrM
  obtain ⟨hR₀, hNR'⟩ := Value.StructAlong.split_fw hR hrN
  have hσN := Read.structAt_toBC hrN hR₀
  rw [hα] at hsubTF
  rcases BC.SubtypeTF.structPath_inv hσN hfwf hsubTF with
    ⟨τu, hstu, hsubu, hrep⟩ | ⟨Q₁, e, Q₂, τ₂, hQe, hst₂, hnh⟩ | hdr
  · rw [hFe] at hstu
    cases hstu.det hst
    rw [BC.Ty.alphaS_empty] at hsubu
    have hwN : N.toBC.WellFormed D Δ.toBC := hσN.wellFormed hfwf
    obtain ⟨hfN, hcN, hwb⟩ := BC.SubtypeTF.bot_premises hD hwN hsubu
    /- the rule at the stop, and the rebuild of the field -/
    have hrule : ∀ N' : Value, BC.Forgettable D Δ.toBC Γh' ∅ false N'.toBC →
        BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ.toBC Γh' ∅ N'.toBC (.bot τ_b) :=
      fun N' hf' hcomp => .bot rfl rfl hf' (hcN.trans hcomp.symm) hwb
    have hreb : ∀ u v', BC.SubtypeTF D Δ.toBC Γh' ∅ u.toBC (.bot τ_b) → Write vs[k] R₀ u v' →
        BC.SubtypeTF D Δ.toBC Γh' (Value.alphaAt Γh' ∅ root Q) v'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
      intro u v' hu hwv
      rw [hα]
      exact hrep _ _ (Write.toBC_replaceAt_struct R₀ hR₀ hrN hwv)
        (by rw [BC.Ty.alphaS_empty]; exact hu)
    /- the first mutable borrow below `N` on the way to `M` -/
    rcases Value.LoanSpineAlong.firstMB_m404B R' N (Value.StructAlong.loanSpine R' hNR') with
      ⟨R₁, R₂, ℓ', α₀', α', τ_p_0', τ_p', w', rfl, hfs, hrY⟩ | ⟨R₁, R₂, u, rfl, -, hru, -⟩ | hfs
    · have hhard : vs[k].HardFreeAlong_m404B (R₀ ++ R₁) := by
        intro P' S y hPS hry
        refine Value.StructAlong.hardInit_strict P' (S := S ++ .deref :: R₂) ?_ (by simp) hry
        rw [← List.append_assoc, ← hPS, List.append_assoc]
        exact hR
      exact Env.progress_forgStop_m404B hpp hdg hk hb hQ hrK hTd hk' htrig hcur
        (Value.StructAlong.loanSpine _ hR) hrN hfN hrule hreb hfs hrY hhard
        (Env.crossSafeF_of_outermost_m471B hout (Y := .deref :: R₂) (by simp)) hHA
    · exact (Value.StructAlong.not_loan_m409B hNR' hru).elim
    · have hRd : vs[k].StructAlong (R₀ ++ (R' ++ [.deref])) := by
        rw [← List.append_assoc]
        exact Value.StructAlong.append hrM hR (by simp [Value.StructAlong])
      have hhard : vs[k].HardFreeAlong_m404B (R₀ ++ R') := by
        intro P' S y hPS hry
        refine Value.StructAlong.hardInit_strict P' (S := S ++ [.deref]) ?_ (by simp) hry
        rw [← List.append_assoc, ← hPS]
        rw [← List.append_assoc] at hRd
        exact hRd
      exact Env.progress_forgStop_m404B hpp hdg hk hb hQ hrK hTd hk' htrig hcur (R₂ := [])
        (Value.StructAlong.loanSpine _ hRd) hrN hfN hrule hreb hfs hNM hhard
        (Env.crossSafeF_of_outermost_m471B hout (Y := []) (by simp)) hHA
  · rw [hFe] at hst₂
    rw [hQe] at hst
    exact absurd (hst.prefix_structHead hst₂) hnh
  · exact absurd (Env.foldDRTSafe_of_outer_m471B hwfL hb hk hQ hrK hTd hk' hR₀
      (by rw [hα]; exact hdr) (Env.crossSafeF_of_outermost_m471B hout (Y := R') (by simp))) hnT

/-- **The dead-node case with a forgettable trigger makes progress** (round m426B): at a
    current-frame trigger `M = MB(ℓ, α₀, some a, τ_p_0, τ_p, w)` in the dead-node class
    (`Env.TrigDeadNode_m409B`: its fold field's declared type reads `&β mut (P | C)`, `β` dead, at
    `M`'s structural path `R`, the field typed at the empty index) whose BC view
    `&a mut (τ_p | w)` is forgettable at the empty index outside (`hfM`), the field's typing inverted along `R`
    (`BC.SubtypeTF.structPath_inv`) reaches the dead node (a node judgement strictly above is
    impossible: the type is structural down to `R`; a Dead-Right crossing above is the tied class
    `hnT`); there Subtype-MutableBorrow-Dead-Right accepts every forgettable compatible value (the
    compatibilities from the well-formed source and target), so ESC-WRAP's DEAD-RIGHT-F at `M`
    itself (`Env.progress_forgStop_m404B`, `N = M`, the structural path hard-free) is a step. At
    the call-return End this is where the RC-carry (`reports/bc3-wI-m405.md` round 5) sends a
    dead-node trigger failing (R): its forgettable cover, pushed down to `M`. -/
theorem Env.progress_trigDeadForg_m426B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁) {i : Nat} {x : String}
    {root : Value} (hb : Ω₁.bindings[i]? = some (.named x, root)) {W : PathElems}
    (htrig : Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W)
    (hcur : i < Ω₁.curFrame.bindings.length) {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω₁ ⟨i, W⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hnT : ¬ Env.FoldDRTSafe_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i root)
    (hdn : Env.TrigDeadNode_m409B D (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root W)
    (hfM : BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ false
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC)
    (hout : ∀ W₁ Z₁, W = W₁ ++ Z₁ → Z₁ ≠ [] →
      ¬ Env.WalkTrigSubj_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i W₁)
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω₁ := hcons ▸ hc.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  set Γh' := Env.hctx (Γ.endLifetimes Alpha) Ω₁
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, T_d, F, β, P, C, rfl, hQ, hrK, hTd, hF, hα,
    hR, hst, hβ⟩ := hdn
  have hmem : (BC.Binder.named x, root) ∈ Ω₁.bindings := List.mem_of_getElem? hb
  have hl : Ω₁.lookup i = some root := by simp [Env.lookup, hb]
  /- the field's typing, at the empty index -/
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem) hQ
  obtain ⟨T_d', hT', -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  cases hTd.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  obtain ⟨hkF, hFe⟩ := List.getElem?_eq_some_iff.mp hF
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hsubBC : BC.Subtype D Δ.toBC Γh' (Value.alphaAt Γh' ∅ root Q) vs[k].toBC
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
  have hσM := Read.structAt_toBC hrM hR
  rw [hα] at hsubTF
  rcases BC.SubtypeTF.structPath_inv hσM hfwf hsubTF with
    ⟨τu, hstu, hsubu, hrep⟩ | ⟨Q₁, e, Q₂, τ₂, hQe, hst₂, hnh⟩ | hdr
  · rw [hFe] at hstu
    cases hstu.det hst
    rw [BC.Ty.alphaS_empty] at hsubu
    /- the compatibilities of Subtype-MutableBorrow-Dead-Right at the dead node -/
    have hwM : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
      hσM.wellFormed hfwf
    have hs := hsubu.toSubtype
    have hcM : BC.Compat D (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC
        (.mutBorrow (BC.LftVar.ofOpt β) P C) := hs.wf_compat hD hwM
    have hPC : BC.Compat D P C := (BC.Ty.WellFormed.mutBorrow_iff.mp (hs.wf_fwd hD hwM)).1
    /- the rule at the stop, and the rebuild of the field -/
    have hrule : ∀ N' : Value, BC.Forgettable D Δ.toBC Γh' ∅ false N'.toBC →
        BC.Compat D N'.toBC (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC →
        BC.SubtypeTF D Δ.toBC Γh' ∅ N'.toBC (.mutBorrow (BC.LftVar.ofOpt β) P C) :=
      fun N' hf' hcomp => .mutBorrowDeadRight (α := β) (τ_p := P) (τ_c := C)
        (by rw [BC.LftVar.monadLift_eq_ofOpt]) hβ hf' hPC
        (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact hcomp.trans hcM)
    have hreb : ∀ u v', BC.SubtypeTF D Δ.toBC Γh' ∅ u.toBC (.mutBorrow (BC.LftVar.ofOpt β) P C) →
        Write vs[k] R u v' →
        BC.SubtypeTF D Δ.toBC Γh' (Value.alphaAt Γh' ∅ root Q) v'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
      intro u v' hu hwv
      rw [hα]
      exact hrep _ _ (Write.toBC_replaceAt_struct R hR hrM hwv)
        (by rw [BC.Ty.alphaS_empty]; exact hu)
    /- DEAD-RIGHT-F at `M` itself: the structural path is hard-free -/
    have hRd : vs[k].StructAlong (R ++ [.deref]) :=
      Value.StructAlong.append hrM hR (by simp [Value.StructAlong])
    have hhard : vs[k].HardFreeAlong_m404B (R ++ []) := by
      intro P' S y hPS hry
      refine Value.StructAlong.hardInit_strict P' (S := S ++ [.deref]) ?_ (by simp) hry
      rw [← List.append_assoc, ← hPS, List.append_nil]
      exact hRd
    exact Env.progress_forgStop_m404B hpp hdg hk hb hQ hrK hTd hk' htrig hcur (R₁ := []) (R₂ := [])
      (Value.StructAlong.loanSpine _ (by simpa using hRd)) hrM hfM hrule hreb trivial
      (.base rfl rfl) hhard (Env.crossSafeF_of_outermost_m471B hout (Y := []) (by simp)) hHA
  · rw [hFe] at hst₂
    rw [hQe] at hst
    exact absurd (hst.prefix_structHead hst₂) hnh
  · exact absurd (Env.foldDRTSafe_of_outer_m471B hwfL hb hk hQ hrK hTd hk' hR
      (by rw [hα]; exact hdr) (Env.crossSafeF_of_outermost_m471B hout (Y := []) (by simp))) hnT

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

/-- **The dead-node case is refuted by a dead-good node at a visible prefix** (round m466B; G_vis of
    the trigger cover, `Env.trigDeadNode_false_m409B` with the dead-good node `n` in place of the
    root): `n` lies at or above the trigger's fold (folds are opaque), so the fold field's declared
    type is dead-good (`Value.foldFieldDeadGood_m409B` from `n`), and `M` passes (R) or is crossed by
    Dead-Right only — the tied class `hnT`. -/
theorem Env.trigDeadNode_falseG_m466B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ Ω₁ : Env}
    (hc : Env.SimInvariantCore D Δ Γ Ω₁) {i : Nat}
    {x : String} {root : Value} (hb : Ω₁.bindings[i]? = some (.named x, root))
    {W : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω₁ ⟨i, W⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω₁) ∅ w τ_p)
    (hnT : ¬ Env.FoldDRTSafe_m471B D Δ Γ Ω₁ i root)
    (hg : ∃ (Q₀ R₀ : PathElems) (n : Value), W = Q₀ ++ R₀ ∧ root.VisibleAlong Q₀ ∧
      Read root Q₀ n ∧ BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω₁) n.toBC)
    (hout : ∀ W₁ Z₁, W = W₁ ++ Z₁ → Z₁ ≠ [] → ¬ Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω₁ i W₁)
    (hdn : Env.TrigDeadNode_m409B D (Env.hctx Γ Ω₁) root W) : False := by
  have hgv : Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω₁) root W := hg
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω₁ := hcons ▸ hc.core.wellFormedAndLive
  have hhw := hc.hiddenWf
  have hD : D.WellFormed := hwfL.declsWf
  set Γh := Env.hctx Γ Ω₁
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, T_d, F, β, P, C, rfl, hQ, hrK, hTd, hF, hα, hR,
    hst, hβ⟩ := hdn
  have hmem : (BC.Binder.named x, root) ∈ Ω₁.bindings := List.mem_of_getElem? hb
  have hl : Ω₁.lookup i = some root := by simp [Env.lookup, hb]
  have hwfR := hwfL.bindingsWf _ hmem
  /- the dead-good node lies at or above the fold -/
  obtain ⟨Q₀, R₀, nd, hPQ, hvis, hrn, hdgn⟩ := hg
  obtain ⟨X, hQX⟩ : ∃ X, Q = Q₀ ++ X := by
    rcases List.append_eq_append_iff.mp hPQ with ⟨a', hQa, -⟩ | ⟨c', hQc, -⟩
    · cases a' with
      | nil => exact ⟨[], by simpa using hQa.symm⟩
      | cons e S =>
          exfalso
          rw [hQa] at hvis
          obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hrK _).mp hvis
          obtain ⟨c, hc', -⟩ := Value.visibleAlong_cons.mp hvK
          cases e with
          | var | deref | loan | cycle | bot | ifThenElse | field _ =>
              simp [Value.visibleChildAt] at hc'
    · exact ⟨c', hQc⟩
  subst hQX
  obtain ⟨nd', hnd', hrX⟩ := Read.split hrK
  rw [Read.det hnd' hrn] at hrX
  have hXs : nd.FoldedSpineAlong X := ((Value.FoldedSpineAlong.append_iff_tuD hrn).mp hQ).2
  obtain ⟨Α', hwn⟩ := hwfR.read hrn hD
  have hahn : nd.AnchorsHidden := (hhw.2.2.2 _ _ hmem).read_visible hvis hrn
  have hhln : nd.HiddenLive Γh := fun η hη =>
    Env.hiddenLive_of_lookup_hctx hl _ η (hrn.hidden_subset η hη)
  have hgF := Value.foldFieldDeadGood_m409B hD hXs hrX hwn hahn hhln hdgn hTd hF
  /- the field's typing, at the empty index -/
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hQ
  obtain ⟨T_d', hT', -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  cases hTd.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  obtain ⟨hkF, hFe⟩ := List.getElem?_eq_some_iff.mp hF
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hsubBC : BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root (Q₀ ++ X)) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := hty trivial k hk hk'
  have hsubTF := hsubBC.toTransFree hD hfwf
  /- the trigger, read in the field -/
  have hrW : Read root ((Q₀ ++ X) ++ .field k :: R) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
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
  have hT : ∀ R' : PathElems, vs[k].StructAlong R' →
      Env.CrossSafeF_m471B D Δ Γ Ω₁ i ((Q₀ ++ X) ++ .field k :: R') →
      BC.SubtypeTF.DeadRightAlong D Δ.toBC Γh ∅ vs[k].toBC F (PathElems.toBCS R') →
      Env.FoldDRTSafe_m471B D Δ Γ Ω₁ i root := by
    intro R' hR' hsafe hdr
    rw [← hFe] at hdr
    exact Env.foldDRTSafe_of_outer_m471B hwfL hb hk hQ hrK hTd hk' hR' (by rw [hα]; exact hdr)
      hsafe
  rw [hα] at hsubTF
  rcases Value.deadNode_R_or_DR_m409B (hFe ▸ hgF) hfwf (hFe ▸ hsubTF) hR hrM
      (hFe ▸ hst) hβ with hR' | hdr | hdr
  · exact hnt hR'
  · /- round m471B: the DEAD-RIGHT-F inside the trigger crosses the trigger itself, covered by
       G_vis, and strict prefixes of it, which hold no trigger -/
    have hRd : vs[k].StructAlong (R ++ [.deref]) :=
      Value.StructAlong.append hrM hR (by simp [Value.StructAlong])
    have hsafe := Env.crossSafeF_trigDeref_m471B (Ω₀ := Ω₀) hb hout hgv
    refine hnT (hT (R ++ [.deref]) hRd (by simpa using hsafe) ?_)
    rw [PathElems.toBCS_append_m409B]
    exact hFe ▸ hdr
  · exact hnT (hT R hR (Env.crossSafeF_of_outermost_m471B hout (Y := []) (by simp))
      (hFe ▸ hdr))

/-- **A state of the post-phase walk is done or makes progress** (round m7, w3; the former
    `Env.postWalk_progress_TODO`, its docstring now `Env.ProgressOpen.candidate`'s). The triggers
    T1–T3 give a candidate step (`Env.ProgressOpen.candidate`); when it breaks the walk order
    (`Env.WalkNoSiteAbove`), the outermost pending RightForget or activation site above its
    write is realized first (`Env.progress_of_siteRA_m7w3`). The measure is the lex triple
    `Env.WalkLex`. Round m132D: the trigger T4 (a subject of `Env.P3DNext` still below a pending
    site, `¬ Env.NoPendingSubject`) is dropped with `Env.P3DNext` (its conclusion was discarded by
    `Env.postPhaseWalk_kit`). Round m136D: the walk order is no longer part of the step and the
    trigger T2 is dropped; the dispatch on a pending site is kept (plan P2 restricts it to
    realizable sites). Round m141A (W3b, port of m140D's `Env.postWalk_progressT_m140D`): the
    dispatch is **trigger-driven** — one trigger subject `⟨i, W⟩` is picked
    (`Env.walkTrig_iff_m140D`); if a realizable site lies at a prefix of `W`, the outermost one
    (`Env.SiteOnTrigger_m140D.of_prefix`) is realized (`Env.progress_of_siteRA_m7w3`), else the
    row `candidateT` at that subject. Round m208A (m206C's `Env.postWalk_progress_m206C`,
    `reports/bc3-wC-m206.md` cp. 5): one more case split — the outermost realizable site `Qs` is
    realized only when it is NOT deep below a `⊥` of an outer binding (crate KU2: a buried site
    whose realization would owe a false (U)); when it is, the row `candidateT_m206C` is read at the
    trigger `Qs ++ Z₀` (every realizable site on that path is then buried: two prefixes of one
    path are comparable, a site strictly above `Qs` contradicts outermost, a site at or below
    `Qs` is buried by `Value.BelowBotD.append_m208A`). Round m364A (round I1 of way I,
    `reports/bc3-wI-m357.md` cp. 4 with correction (a) of `reports/bc3-wC-m358.md`): the trigger's
    binding is first shown to be in the current frame — an outer trigger is refuted by
    `Env.WalkTrigSubj_m140D.outer_false_m358C` from the row `Env.WalkOpen.outerInert_m364A`
    (`outer_mb_syn` and the slot burial at the walk's state), before both reads of
    `candidateT_m206C` (round m366A: `outer_mb_syn` at `Ω₁` is the hypothesis `hmb`, proved by B8,
    `Env.OuterMbSyn_m353I.walkState_m366A`; round m374A: the slot burial is the hypothesis `hsb`,
    proved by B8, `Env.OuterSlotSubjBuried_m355C.walkState_m374A`, the row
    `Env.WalkOpen.slotBuried_m366A` deleted); so the buried-site branch (an OUTER binding) is gone, every produced W /
    AL step is current-frame, and arm (A) of `candidateT_m206C`'s owed fact is refuted
    (`Env.CandTOwed_m322B.step`). Round m386B (P4 of `reports/bc3-wI-m381.md`, the repair of
    crate KDR of `reports/bc3-wC-m383.md` cp. 2): in the no-site branch a tied Dead-Right crossing
    of a fold of the binding (`Env.FoldDeadRightSomewhereT_m239B`) is rewritten first
    (`Env.progress_foldDRT_m239B`, site-free); otherwise the row `candidateT_m206C` is read at the
    reduced current-frame subject (`Env.WalkTrigSubj_m140D.curView_m386B`, from the hypotheses
    `hlen` — the current frame's length at the walk state, B8 — and `hfks` — the walk state's
    pre-wrap FKS, `Env.postWalk_carry`). Round m396B (R-DP of `reports/bc3-wI-m390.md`): the
    hypothesis `hfv` — F‴ₕ (`Env.FksViewHidUnprot_m112D`) at the walk state, B8 — closes DP-CH
    (`Env.trigKillView_m396B`). Round m409B (DG-dispatch of `reports/bc3-wI-m403.md`): the
    hypothesis `hdgW` — DEAD-GOOD at the walk state (`Env.DeadGoodW_m403I`, B8) — refutes the
    dead-node case at an endable entry root (`Env.trigDeadNode_false_m409B`); the row takes `hdn`.
    Round m471B (`reports/bc3-wB-m471.md`): the dispatch returns an ORDERED step (`Env.OrdStep_m466B`,
    one keeping the trigger cover): the trigger is the outermost one on its path, every step taken at a
    prefix of it is located there (`Env.crossSafeF_of_outermost_m471B`), the tied Dead-Right test is the
    safe one (`Env.FoldDRTSafe_m471B`), the RAISE-DR test's step crosses no selected borrow; with the
    cover at the state (`htc`) the dead-node case is dispatched and the row takes `¬ TrigDeadNode`. -/
theorem Env.postWalk_progress_m7w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
    (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hmb : Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁)
    (hsb : Env.OuterSlotSubjBuried_m355C Ω₀ Ω₁)
    (hlen : Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length)
    (hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hfv : Env.FksViewHidUnprot_m112D D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hdgW : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁)
    (htc : Env.TrigCov_m466B D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁)
    (hnd : ¬ Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∨
      Env.LandingTriggerI_m140D Ω₀ Ω₁) :
    ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  obtain ⟨i, W₁, ht₁⟩ := Env.walkTrig_iff_m140D.mp hnd
  /- round m466B: the OUTERMOST trigger on that path (no trigger at a strict prefix of its path in
     its binding, `Env.walkTrig_outermost_m454A`): a site realized at a prefix of it crosses no
     trigger -/
  obtain ⟨W, -, -, ht, hout⟩ := Env.walkTrig_outermost_m454A ht₁
  obtain ⟨x, root, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := ht.normal
  /- round m364A (round I1 of way I, correction (a) of `reports/bc3-wC-m358.md`): the trigger is
     at a current-frame binding — an outer one is refuted by `outer_mb_syn` and the slot burial
     at the walk's state (round m366A: `outer_mb_syn` is the hypothesis `hmb`; round m374A: the
     slot burial is the hypothesis `hsb`, proved by B8 over C3's slots,
     `Env.OuterSlotSubjBuried_m355C.walkState_m374A`; the row `Env.WalkOpen.slotBuried_m366A` is
     deleted) -/
  have hcur : i < Ω₁.curFrame.bindings.length := by
    refine Nat.lt_of_not_le fun hi => ?_
    exact ht.outer_false_m358C hi hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.hiddenWf hmb hsb
  by_cases hra : ∃ Q' Z, W = Q' ++ Z ∧
      Value.RealizableSiteRA_m135D D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q'
  · obtain ⟨Q', Z, hW, hs⟩ := hra
    obtain ⟨Qs, hst, Y, hWY⟩ := Env.SiteOnTrigger_m140D.of_prefix ht hW hs
    /- round m471B: the site lies at a prefix of the outermost trigger -/
    exact Env.progress_of_siteRA_m7w3 hpp hdgW hb hst (fun h => absurd h.1 (Nat.not_le.mpr hcur))
      hcur (fun W₁ Z₁ hQs hZ => hout W₁ (Z₁ ++ Y) (by rw [hWY, hQs]; simp) (by simp [hZ])) hHA
  · /- round m386B (crate KDR): a tied Dead-Right crossing is rewritten first; round m471B: at a
       safe location only (a DEAD-RIGHT-F crossing a failing trigger covered only by its own
       forgettability is not taken) -/
    by_cases hT : Env.FoldDRTSafe_m471B D Δ (Γ.endLifetimes Alpha) Ω₁ i root
    · exact Env.progress_foldDRT_m239B hpp hdgW hb ht hT hcur hHA
    /- round m396B (P6a, crate KD3C): a RAISE-DR at a nested fold is taken next (round m471B: it
       crosses no subject of the trigger cover, the test forbids a selected crossing) -/
    by_cases hR : Env.RaiseDRSomewhereT_m396B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ i root
    · obtain ⟨Ω₂, h, hk⟩ := Env.PostWalkStepRD_m385I.of_raiseDRT_m396B
        hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb hcur hR
        (fun Ω' h' => hHA Ω' (.inr (.inr (.inr (.inr h')))))
      exact ⟨Ω₂, ⟨.inr (.inr (.inr (.inr h))), hk⟩, h.walkLex⟩
    obtain ⟨ℓ, α₀, a, τ_p_0, τ_p, w, hr, hα, hch, hin, hkt, hnt⟩ := ht.curView_m386B hcur hlen hfks
    /- round m409B: the forgotten-above case (a `⊥` of the field type at or above the trigger) is
       a DEAD-RIGHT-F -/
    by_cases hB : Env.TrigBotAbove_m409B D (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root W
    · exact Env.progress_trigBotAbove_m409B hpp hdgW hb ht hcur hr hT hB hout hHA
    /- round m426B: a dead-node trigger whose BC view is forgettable is a DEAD-RIGHT-F at itself -/
    by_cases hDF : Env.TrigDeadNode_m409B D (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root W ∧
        BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ false
          (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC
    · exact Env.progress_trigDeadForg_m426B hpp hdgW hb ht hcur hr hT hDF.1 hDF.2 hout hHA
    /- round m466B / m471B: the dead-node case does not reach the row — the trigger cover holds at
       every walk state (every step the walk takes is ordered); the trigger is one of its subjects
       and fails (R), so it is forgettable (DEAD-RIGHT-F at itself, the branch above) or has a
       dead-good node at a visible prefix (refuted) -/
    have hcore := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hndn : ¬ Env.TrigDeadNode_m409B D (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root W := by
      intro hd
      have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
      have hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω₁ :=
        hcons ▸ hcore.core.wellFormedAndLive
      have hD : D.WellFormed := hwfL.declsWf
      have hs := Env.trigSubj_of_trigger_m466B hwfL.consHidesNothing hb hcur hr hα hch hin
      rcases htc _ _ _ _ _ _ _ _ _ hs hin with hR' | ⟨Α, ins, hf⟩ | hg
      · exact hnt hR'
      · have hmem : (BC.Binder.named x, root) ∈ Ω₁.bindings := List.mem_of_getElem? hb
        have hl : Ω₁.lookup i = some root := by simp [Env.lookup, hb]
        have hwM : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
          (((hwfL.bindingsWf _ hmem).weak hD).read
            ((EnvRead.root_iff_m380A hl).mp hr)).toBCWF
        simp only [Value.toBC] at hwM
        refine hDF ⟨hd, ?_⟩
        simp only [Value.toBC]
        refine BC.Forgettable.mutBorrow_any_alpha_m239B (Α := Α) (inside := ins) hD hwM ?_
        rw [BC.LftVar.monadLift_eq_ofOpt]
        simpa [BC.LftVar.ofOpt] using hf
      · exact Env.trigDeadNode_falseG_m466B (Ω₀ := Ω₀) hcore hb hr hnt hT hg hout hd
    exact Env.ProgressOpen.residue_TODO (.candidateT_m206C hpp hb hcur hr hα hch hin hkt hnt
      (fun Q' Z hW hs => hra ⟨Q', Z, hW, hs⟩) hT hfks hfv hR hndn hB hout)

/-- **Progress at a failing ARB-direct subject** (round m332A, A3 of `reports/bc3-wI-m323.md`):
    when the new `Done` clause `Env.FksV2RArbCur_m323I` fails at a reached walk state, an AWc
    step (`Env.PostWalkStepAWc_m419I`, the fourth disjunct; AW until round m423B) lowers the
    measure; it exists on the proved routes (P) (`Env.SimInvariantCore.arbRouteP_m332A`) and (⊥)
    (`Env.SimInvariantCore.arbRouteB_m332A`); when no AWc step exists, the row
    `Env.ProgressOpen.arbCurStep_m323I` is read. Round m346B: the routes are now the loan-aware
    search at the outermost crossing (`Env.SimInvariantCore.arbCurStep_m346B`, C2 + C4); the row
    is read with its residue `Env.ArbCurResidue_m346B` only (round m423B: (L) and (S)). Round
    m428B (R-ARB): a RAISE-DR step (`Env.PostWalkStepRD_m385I`, now through activated reserved
    borrows) is taken when one exists; the row is read only when there is none. Round m431B
    (R-XF): DEAD-GOOD at the walk state (`hdg`, B8's `hdgW`) is passed; the search is
    `Env.SimInvariantCore.arbCurStepX_m431B` (the whole content path, DEAD-GOOD crossing facts,
    DG-3 at `M`); the row is read with the residue `Env.ArbCurResidueX_m431B`, and with the
    negations of the C5 data (`Env.ArbC5FoldData_m431B`, `Env.ArbC5ArbData_m431B`), which give
    RAISE-DR steps (excluded by `hrd`). Round m434B: the search is
    `Env.SimInvariantCore.arbCurStepS_m434B` (R-XF, then the STUCK closures: `W` at `M`, WRAP-MB at
    a forget-shaped stop, `W` at an anchored mutable-borrow stop); the row's residue is
    `Env.ArbCurResidueS_m434B`. Round m471B: at its states every current-frame IFR subject passes (R)
    (`hrw`, the walk's old `Done`), so every step it takes keeps the trigger cover
    (`Env.PostWalkStep.ordStep_of_fksRW_m471B`); it returns an ORDERED step. -/
theorem Env.postWalk_progressArb_m332A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁)
    (hna : ¬ Env.FksV2RArbCur_m323I D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hrw : Env.FksV2RW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁) :
    ∃ Ω₂, Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  /- round m471B: every current-frame IFR subject passes (R) here, so every step is ordered -/
  have hord : ∀ Ω₂, Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ →
      Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ :=
    fun Ω₂ hs => Env.PostWalkStep.ordStep_of_fksRW_m471B hrw hs (fun a => by rw [(hHA _ hs).1])
      (fun p => by rw [(hHA _ hs).2])
  by_cases haw : ∃ Ω₂, Env.PostWalkStepAWc_m419I D Δ (Γ.endLifetimes Alpha) Ω₁ Ω₂
  · obtain ⟨Ω₂, h⟩ := haw
    exact ⟨Ω₂, hord _ (.inr (.inr (.inr (.inl h)))), h.walkLex⟩
  · unfold Env.FksV2RArbCur_m323I at hna
    push Not at hna
    obtain ⟨π_b, ℓ, α₀, α, τ_p_0, τ_p, w, hr, hnv, hα, hch, hcur, harb, hnt⟩ := hna
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcore, -⟩ := id hpp
    rcases hcore.arbCurStepS_m434B hdg hr hα hcur harb hnt with h | hres
    · exact absurd h haw
    · by_cases hrd : ∃ Ω₂, Env.PostWalkStepRD_m385I D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂
      · obtain ⟨Ω₂, h⟩ := hrd
        exact ⟨Ω₂, hord _ (.inr (.inr (.inr (.inr h)))), h.walkLex⟩
      · obtain ⟨Ω₂, hs, hlt⟩ := Env.ProgressOpen.residue_TODO
          (.arbCurStep_m323I hpp hr hnv hα hch hcur harb hnt hres haw hrd
            (fun h => hrd (h.step hcore hdg hcur hα hch hnt))
            (fun h => hrd (h.step hcore hdg hcur hα hnt)))
        exact ⟨Ω₂, hord _ hs, hlt⟩

/-- **The post-phase walk exists** (`Env.walk_of_progressLex3_m7w3` on `Env.WalkLex`'s triple
    `(Env.openMbCount, Env.rlFreeCount, Env.walkNodes)`, F6″ §9.3.5 and round m7: a `leafRes`
    lowers the second, a wrapping leaf over no open borrow the third; each state not done making
    progress by `Env.postWalk_progress_m7w3`): at its end `Env.WrapDone` holds (round m136D: the
    walk is done at `Env.WrapDoneL`, its TC-L half; the FKS v2 deltas come from the row
    `Env.ProgressOpen.fksDeltas_m135D`; round m141A, W3a of `reports/bc3-wD-m140.md`: the walk is
    done at `Env.WrapDoneRW_m140D`, the TC-L half and the walkable part of (R); the rest of (R)
    and (O) come from the rows `fksRRest_m140D` (round m332A: `fksRRestOuter_m323I`) and
    `fksOuterView_m138D` (round m247A: (O) at the
    unhidden views from the hypothesis `hUW`, the row at the hidden views only; round m320B: the
    hidden views by the theorem `Env.fksOuterView_of_premises_m317I`, the row deleted),
    `Env.WrapDone.of_RW_m140D`), no restricted landing trigger (`Env.LandingTriggerI_m140D`)
    remains (round m136D: the arrival trigger `Env.WrapArrivalTrigger` and the
    conclusion `Env.WrapDoneArrivals` are dropped — B8, the kit's only caller, discarded it).
    Round m132D: the round-59 conjunct "no subject of `Env.P3DNext` is still below a pending site" (`Env.NoPendingSubject`) and the hypothesis
    `hP3` (`Env.P3DNext` along the walk) are dropped: `Env.postPhaseWalk_kit` discarded the
    conjunct, and `hP3` only filled a component of `Env.ProgressPremises` no proved lemma read.
    Round m332A (`reports/bc3-wI-m323.md` A3–A4, `reports/bc3-wC-m327.md`; m319C's FALSE use of
    the former row `fksRRest_m140D` at TC3-ARB(a)): the walk's `Done` gains the clause
    `Env.FksV2RArbCur_m323I` (the ARB-direct current-frame part of (R)), established by AW steps
    (`Env.postWalk_progressArb_m332A`); the rest of (R) is assembled by
    `Env.WrapDone.of_RWA_m323I` from that clause and the narrowed row
    `Env.ProgressOpen.fksRRestOuter_m323I` (outer frames only). Round m366A (B4 of design D3): the
    hypothesis `hmbW` (`outer_mb_syn` at every reached state, proved by B8 from the End's entry,
    `Env.OuterMbSyn_m353I.walkState_m366A`) is passed to the dispatch, replacing the first half of
    the former row `Env.WalkOpen.outerInert_m364A`. Round m374A: so is the hypothesis `hsbW` (the
    slot burial C1 at every reached state, proved by B8, `Env.OuterSlotSubjBuried_m355C.walkState_m374A`),
    replacing the deleted row `Env.WalkOpen.slotBuried_m366A` (its second half). Round m386B (P3–P4
    of `reports/bc3-wI-m381.md`): the hypotheses `hlenW` (the current frame's length at every
    reached state, B8's `Env.curLen_walkState_m386B`) and `hfksW` (the pre-wrap FKS at every
    reached state, `Env.postPhaseWalk_kit` from `Env.postWalk_carry`) are passed to the dispatch
    (round m396B: so is `hfvW`, F‴ₕ at every reached state, B8; round m409B: so is `hdgW`,
    DEAD-GOOD at every reached state, B8);
    the narrowed row `fksRRestOuter_m323I` (outer activated content) is completed by
    `Env.fksRRestOuter_of_mbSyn_m386B` with `hmbW` at the walk's end. Round m471B: the walk goes along
    ORDERED steps (every dispatch returns one), so `htcW` gives the trigger cover at every state it
    reaches. -/
theorem Env.postPhaseWalk_walk {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env} {Γh : BC.LftCtx}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω)
    (hf : Env.OuterFrozen (Γ.endLifetimes Alpha) Ω)
    (hp : Env.OuterPinned (Γ.endLifetimes Alpha) Ω)
    (hpl : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω)
    (horc : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hac : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω)
    (hvf : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hll₀ : Env.LoansLandedOuter D Γ Ω₀)
    (hPin : ReorgEnd.PinIfHard_m447A D Δ Γ Alpha Ω₀)
    (hΓh : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Γh = Env.hctx (Γ.endLifetimes Alpha) Ω₁)
    (hcoreW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hUW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Call.Env.OuterCurKillStepsU_m234I D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hmbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁)
    (hsbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.OuterSlotSubjBuried_m355C Ω₀ Ω₁)
    (hlenW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length)
    (hfksW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hfvW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.FksViewHidUnprot_m112D D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hdgW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁)
    (htcW : ∀ Ω₁, Relation.ReflTransGen (Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.TrigCov_m466B D Δ (Γ.endLifetimes Alpha) Ω₁) :
    ∃ Ω_w, Relation.ReflTransGen
        (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k))
        Ω.dropDeadHidden Ω_w ∧
      Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω_w ∧ ¬ Env.LandingTriggerI_m140D Ω₀ Ω_w := by
  obtain ⟨Ω_w, hwk, hdL, hArb, hnl⟩ := Env.walk_of_progressLex3_m7w3
    (I := fun Ω₁ => Relation.ReflTransGen (Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁)
    (Done := fun Ω₁ => Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
      Env.FksV2RArbCur_m323I D Δ (Γ.endLifetimes Alpha) Ω₁ ∧ ¬ Env.LandingTriggerI_m140D Ω₀ Ω₁)
    (fun Ω₁ => (Ω₁.openMbCount, Ω₁.rlFreeCount, Ω₁.walkNodes)) (fun Ω₁ hreachO => by
      have hreach := Env.OrdStep_m466B.reach hreachO
      /- round m471B: every walk step keeps the hidden lifetimes and the anchor pairs -/
      have hHA : Env.WalkHA_m471B D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ := fun Ω₂ hs => by
        obtain ⟨-, -, -, -, hh, ha, -⟩ := hs.carry (hcoreW Ω₁ hreach) (hfksW Ω₁ hreach)
        exact ⟨hh, ha⟩
      by_cases hdone : Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
          Env.FksV2RArbCur_m323I D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
          ¬ Env.LandingTriggerI_m140D Ω₀ Ω₁
      · exact .inl hdone
      · refine .inr ?_
        have hpp₁ : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁ :=
          ⟨hinv, ⟨_, _, _, hbatch, hsteps, hinvf, hend⟩, hw, hd, hc, hacyc, hhw, hf, hp, hpl, horc,
            hac, hvf, hreach, hgroup, hll₀, hΓh Ω₁ hreach, hcoreW Ω₁ hreach, hPin⟩
        by_cases hold : Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
            ¬ Env.LandingTriggerI_m140D Ω₀ Ω₁
        · /- round m332A: the old `Done` holds, the ARB-direct clause fails: an AW step -/
          obtain ⟨Ω₂, hs, hlt⟩ := Env.postWalk_progressArb_m332A hpp₁ (hdgW Ω₁ hreach)
            (fun ha => hdone ⟨hold.1, ha, hold.2⟩) hold.1.2 hHA
          exact ⟨Ω₂, hs, hreachO.tail hs, hlt⟩
        · have hnd : ¬ Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∨
              Env.LandingTriggerI_m140D Ω₀ Ω₁ := by
            by_cases h₁ : Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁
            · by_cases h₃ : Env.LandingTriggerI_m140D Ω₀ Ω₁
              · exact .inr h₃
              · exact absurd ⟨h₁, h₃⟩ hold
            · exact .inl h₁
          obtain ⟨Ω₂, hs, hlt⟩ := Env.postWalk_progress_m7w3 (Φ := Φ) hpp₁ (hmbW Ω₁ hreach)
            (hsbW Ω₁ hreach) (hlenW Ω₁ hreach) (hfksW Ω₁ hreach) (hfvW Ω₁ hreach)
            (hdgW Ω₁ hreach) (htcW Ω₁ hreachO) hHA hnd
          exact ⟨Ω₂, hs, hreachO.tail hs, hlt⟩)
    Ω.dropDeadHidden .refl
  replace hwk := Env.OrdStep_m466B.reach hwk
  have hppw : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω_w :=
    ⟨hinv, ⟨_, _, _, hbatch, hsteps, hinvf, hend⟩, hw, hd, hc, hacyc, hhw, hf, hp, hpl, horc,
      hac, hvf, hwk, hgroup, hll₀, hΓh Ω_w hwk, hcoreW Ω_w hwk, hPin⟩
  exact ⟨Ω_w, hwk, Env.WrapDone.of_RWA_m323I hdL hArb
    (Env.fksRRestOuter_of_mbSyn_m386B (hmbW Ω_w hwk) (hcoreW Ω_w hwk).hiddenWf)
    (Env.FksV2O_m140D.of_halves_m247A (hUW Ω_w hwk)
      (Env.fksOuterView_of_premises_m317I hppw)), hnl⟩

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
        (hf.write hwR hrK₁ (ih (hf.read hrK₁)) fun _ => hin.anchors.1)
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
          exact hf.write hwR hrK₁ (ih (hf.read hrK₁)) fun _ => hin.anchors.1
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
      (fun _ => hrw.anchors.1),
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
  rcases hs with hs | ⟨i, hfd, -⟩ | hs | hs | hs
  rotate_left
  · exact hfd.kitRest_m16w3 hk
  · exact hs.kitRest hk
  · /- round m332A: an AW step writes a dead borrow retaining the node (round m458B: any leaf) -/
    obtain ⟨-, π, n, d, hr, hw, hdw, -⟩ := hs
    exact hk.actLeafWrite_m458B hdw hr hw
  · /- round m391A: a RAISE-DR step, as a chain -/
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

/-- **The post-phase walk** (the former `Env.postPhaseWrap_kit` over `Env.PostWalkStep`): after
    the closing End and the drop of the hidden shared loans at `∅`, the walk reaches a state of
    `sim_inv` up to policy P's pins, with the same BC image, the outer frames transported, the same
    hidden lifetimes and anchor pairs, the variable payloads and pin premises kept, no landing
    trigger left (round m141A: the restricted one, `Env.LandingTriggerI_m140D`; round m136D: the conclusion `Env.WrapDoneArrivals` dropped, its only caller
    discarded it), and every property kept by the walk's steps (round m139A: at the walk's own
    gate, `Env.WalkStableAt`; `Env.WalkStable.toAt_m139A` for a gate-free one) carried.
    Round m127I: the conjunct `Env.P3DK` at the walk's end (from `Env.P3DNext.done_m8w3` and the
    row `Env.ProgressOpen.deadSiteLanded`) is dropped — its only caller (B8,
    `Call/Framing/Refinement/MetadataChoice.lean`) discarded it — and the row with it. Round m132D
    (`reports/bc3-wI-m130.md` plan R1): the hypothesis `hP3` (`Env.P3DNext` at every walk state)
    is dropped; it only filled the `Env.P3DNext` component of `Env.ProgressPremises`, which no
    proved lemma read. Round m366A: the hypothesis `hmbW` (`outer_mb_syn` at every reached walk
    state, supplied by B8) is forwarded to `Env.postPhaseWalk_walk`. Round m374A: so is the
    hypothesis `hsbW` (the slot burial C1 at every reached walk state, supplied by B8 from
    `Env.OuterSlotSubjBuried_m355C.walkState_m374A`; it replaces the deleted row
    `Env.WalkOpen.slotBuried_m366A`). Round m386B: so is the hypothesis `hlenW` (the current
    frame's length at every reached walk state, supplied by B8 from
    `Env.curLen_walkState_m386B`), and the walk's pre-wrap FKS at every reached state
    (`Env.postWalk_carry`) is passed as `hfksW`. Round m396B (R-DP): so is the hypothesis `hfvW`
    (F‴ₕ at every reached walk state, supplied by B8 from `ReorgEnd.fksVH_walkStart_m303I` and
    `Env.FksViewHidUnprot_m112D.postWalkStep_m303I`). Round m409B (DG-thread): so is the hypothesis
    `hdgW` (DEAD-GOOD at every reached walk state, `Env.DeadGoodW_m403I`, supplied by B8 from
    `Env.ExitEndable.of_endableEntryRoots` and `Env.postWalk_carry`'s `toBC`). -/
theorem Env.postPhaseWalk_kit {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω₀)
    (hPin : ReorgEnd.PinIfHard_m447A D Δ Γ Alpha Ω₀)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω)
    (hf : Env.OuterFrozen (Γ.endLifetimes Alpha) Ω)
    (hA : Env.OuterAnchStoredP_m155I (Γ.endLifetimes Alpha) Ω)
    (hp : Env.OuterPinned (Γ.endLifetimes Alpha) Ω)
    (hpl : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω)
    (horc : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hac : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω)
    (hvf : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hll₀ : Env.LoansLandedOuter D Γ Ω₀)
    {Γh : BC.LftCtx}
    (hΓh : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Γh = Env.hctx (Γ.endLifetimes Alpha) Ω₁)
    {S : Set Nat}
    (hsrc : Env.SourceAt D Δ (Env.hctx Γ Ω₀) (Env.hctx Γ Ω₀) (Alpha.filter (· ∉ Ω₀.hidden)) S
      Ω_b)
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω₀.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω₀) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀)
    (hUW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Call.Env.OuterCurKillStepsU_m234I D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hmbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁)
    (hsbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.OuterSlotSubjBuried_m355C Ω₀ Ω₁)
    (hlenW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length)
    (hfvW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.FksViewHidUnprot_m112D D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hdgW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω₁)
    (htcW : ∀ Ω₁, Relation.ReflTransGen (Env.OrdStep_m466B D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.TrigCov_m466B D Δ (Γ.endLifetimes Alpha) Ω₁) :
    ∃ Ω_w, Reorg D Δ (Γ.endLifetimes Alpha) Ω (Γ.endLifetimes Alpha) Ω_w ∧
      Env.SimInvariantPending D Δ (Γ.endLifetimes Alpha) Ω_w ∧ Ω_w.toBC = Ω.toBC ∧
      (∀ Γ₀ : BC.LftCtx, (∀ b ∈ Ω.bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω_w.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden →
        Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω_w) ∧
      Call.FrameTransport Ω.dropDeadHidden.outFrames Ω_w.outFrames ∧
      Ω_w.hidden = Ω.dropDeadHidden.hidden ∧
      Ω_w.anchors.Perm Ω.dropDeadHidden.anchors ∧
      ¬ Env.LandingTriggerI_m140D Ω₀ Ω_w ∧
      ∀ K : Env → Prop, Env.WalkStableAt D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) K → K Ω.dropDeadHidden → K Ω_w := by
  have haa : Env.AnchorsAcyclic Ω :=
    (hinvf.anchorsAcyclic.mono fun _ hp => (hend.mem_anchors.mp hp).1).real
  have hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden :=
    Env.FrozenKillStepsPreWrap.reorgEnd_exit hinv hbatch hsteps hinvf Env.slotForms_m44 hG19 hend
      hsrc hS hSE
  obtain ⟨hdropStep, hstart, htoStart⟩ :=
    Env.dropDeadHidden_simPreWrap hw.declsWf hw hd hc hacyc hhw hf hA hp hpl hfks horc hac hvf haa
  have hcoreW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁ := fun _ hr =>
    (Env.postWalk_carry hr hstart.toCore hstart.frozenKillStepsPre.preWrap).2.1
  have hfksW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω₁ := fun _ hr =>
    (Env.postWalk_carry hr hstart.toCore hstart.frozenKillStepsPre.preWrap).2.2.1
  obtain ⟨Ω_w, hwalk, hdone, hnl⟩ := Env.postPhaseWalk_walk hinv hbatch hsteps hinvf
    hend hw hd hc hacyc hhw hf hp hpl horc hac hvf hgroup hll₀ hPin hΓh hcoreW hUW hmbW hsbW
    hlenW hfksW hfvW hdgW htcW
  obtain ⟨hr, hcore, hfks', hto, hh, ha, hv, hpin, hF⟩ :=
    Env.postWalk_carry hwalk hstart.toCore hstart.frozenKillStepsPre.preWrap
  refine ⟨Ω_w, hdropStep.trans hr, hcore.toPending_wrapDone hfks' hdone, hto.trans htoStart,
    fun Γ₀ hv₀ => hv Γ₀ (Env.VarPayloadsFrozen.dropDeadHidden hv₀), hpin, hF,
    hh, ?_, hnl, fun K hKs hk => ?_⟩
  · rw [ha]
  · clear hr hcore hfks' hto hh ha hv hpin hF hdone hnl
    induction hwalk with
    | refl => exact hk
    | tail _ hlast ih => exact hKs _ _ hlast ih

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ArlNotIfnh
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkChain
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkP3D
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkMeasureArl
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldResFlip
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ActReCheck
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PendingQ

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

/-- Proof-only: **an outer landing slot of the phase** (design R27.37 §3): a mutable loan of
    initial lifetime `α₀` at `P₀` of a named binding outside the current frame of the End's entry
    `Ω₀`, gone at `Ω` (given back), at `Ω`'s coordinates `P`. Round m45 (w3, drop-robust,
    `reports/bc3-w3-m44.md` §2): `P` is `P₀` up to the steps into hidden shared loans of `Ω₀`
    (`Value.HiddenShrErase_m45w3`), which the phase's closing drop erases when they are dead (a
    mutable loan may lie inside a shared loan: crate SL). Round m47 (w3): the place may also be a
    reserved loan's or a reserved borrow's (`Value.SlotLoanAt_m47w3`): their activation lands there,
    or makes a mutable loan there that a later give-back lands on. -/
def Env.LandingSlot (Ω₀ Ω : Env) (i : Nat) (P : PathElems) (α₀ : Lifetime) : Prop :=
  Ω₀.curFrame.bindings.length ≤ i ∧ ∃ (x : String) (r₀ r : Value) (P₀ : PathElems),
    Ω₀.bindings[i]? = some (.named x, r₀) ∧ Ω.bindings[i]? = some (.named x, r) ∧
    r₀.SlotLoanAt_m47w3 P₀ α₀ ∧ Value.HiddenShrErase_m45w3 r₀ P₀ P ∧ ¬ r.LoanAt P α₀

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
    no forgettability source. It subsumes `Env.WrapArrivalTrigger` (argued, R27.37 §2.3). -/
def Env.LandingTrigger (Ω₀ Ω : Env) : Prop :=
  ∃ (i : Nat) (P : PathElems) (α₀ : Lifetime) (S : PathElems) (x : String) (root : Value)
    (ℓ : LoanId) (a₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Env.LandingSlot Ω₀ Ω i P α₀ ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong P ∧ ¬ root.InArlArbContent P ∧
    Read root (P ++ S) (.mutBorrow ℓ a₀ (some a) τ_p_0 τ_p w) ∧ root.ForgetFreeAlong (P ++ S)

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
  | step hk _ _ _ _ hR hrK₁ _ hwR _ _ ih =>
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
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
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
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out) :
    Env.PostWalkStepW D Δ Γ Tr Ω (Ω.update i out) ∧ Env.WalkLex (Ω.update i out) Ω := by
  have hrw : Value.RaiseWrap D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (.res ℓ α₀ τ_p v_c vis β₀ β τ_f τs_l) :=
    .leafRes hk .refl (fun _ _ _ => .refl) hvl hwfK hP hrc hwP hsub hwfK'
  refine ⟨⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs.set k f', ηs, ζ, φ, .field k :: P, _, _,
    hget, hQ, hrK, hrw, hcr, trivial, (hspine.toL_m30w3 _), hunb, hwK, rfl⟩, ?_⟩
  exact Env.WalkLex.of_pair_m7w3
    (Env.walkWrite_lex_lt hget hQ hrK hwK (hrw.lex_lt fun h => h.elim))

/-- **A VML leaf in a field of an anchor is a walk write** (round m10, w3; the step-local half
    of `Env.ProgressOpen.realizeRF`): `N` at a loan-spine path of the field `k` of the fold at
    `Q` becomes `VML(ρ, ρ, N, toBC N, [])` (`Value.RaiseWrap.leafVml` with the anchor's own type
    arguments), an `Env.PostWalkStepW`; it lowers `Env.WalkLex` — the open mutable borrows when
    `N` has one, otherwise, both counts kept, the walk nodes (`hN`: `N` not itself a ⊥ or a VML,
    `reports/bc3-w3-m7.md` §1.3). -/
theorem Env.PostWalkStepW.of_vml_m10w3 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {N f' : Value} {ρ : Lifetime} {τ_N : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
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
    (hleaf : ρ ∈ Γ.frozen ∨ (ρ ∈ Ω.hidden ∧ Ω.InsideFoldedHiding ⟨i, Q ++ .field k :: P⟩ ρ))
    (hspine : Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.field k :: P))
    (hunb : Env.CrossedUnburied D Ω i root (Q ++ .field k :: P))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hN : 0 < N.walkNodes) :
    Env.PostWalkStepW D Δ Γ Tr Ω (Ω.update i out) ∧ Env.WalkLex (Ω.update i out) Ω := by
  have hrw : Value.RaiseWrap D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P) N (.vml ρ τ_N) :=
    .leafVml hk .refl (fun _ _ _ => .refl) hvl hwfK hP hrN hwP hst hlive hforg hkt hvτ hwfK'
  refine ⟨⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs.set k f', ηs, ζ, φ, .field k :: P, _, _,
    hget, hQ, hrK, hrw, hcr, hleaf, (hspine.toL_m30w3 _), hunb, hwK, rfl⟩, ?_⟩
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
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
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
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out) :
    Env.PostWalkStepW D Δ Γ Tr Ω (Ω.update i out) ∧ Env.WalkLex (Ω.update i out) Ω := by
  have hrw : Value.RaiseWrap D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: P) N
      (.arl α' τ_p' τ_c' β' X) :=
    .leafArl hk .refl (fun _ _ _ => .refl) hvl hwfK hP hrN hwP hsub hlv hwfK' hN
  refine ⟨⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs.set k f', ηs, ζ, φ, .field k :: P, _, _,
    hget, hQ, hrK, hrw, hcr, trivial, (hspine.toL_m30w3 _), hunb, hwK, rfl⟩, ?_⟩
  exact Env.WalkLex.of_pair_m7w3
    (Env.walkWrite_lex_lt hget hQ hrK hwK (hrw.lex_lt fun h => h.elim))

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

/-- **The outermost pending RightForget or activation site on a path** (round m7, Route A′):
    among the prefixes of `Q` carrying one, the shortest; none lies strictly above it. -/
theorem Value.PendingSiteRA.outermost_m7w3 {Δ : TyVarCtx} {Γs : BC.LftCtx} {root : Value}
    {Q : PathElems} (h : Value.PendingSiteRA D Δ Γs root Q) :
    ∃ Q', Q' <+: Q ∧ Value.PendingSiteRA D Δ Γs root Q' ∧
      ∀ Q'' Z, Q' = Q'' ++ Z → Z ≠ [] → ¬ Value.PendingSiteRA D Δ Γs root Q'' := by
  classical
  have hex : ∃ j, Value.PendingSiteRA D Δ Γs root (Q.take j) :=
    ⟨Q.length, by rw [List.take_length]; exact h⟩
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

/-- Proof-only (round m7): **the premises of the walk's progress** at a reached state `Ω₁` (those
    of `Env.postWalk_progress_m7w3` but the trigger). -/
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
  Env.P3DNext D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen) Ω₁ ∧
  Γh = Env.hctx (Γ.endLifetimes Alpha) Ω₁ ∧ Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁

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
        (D1). A chain raise goes to exactly the parent crossing walk's assigned arguments (F-WKC3′);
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
        WC14 reads — the whole `sim_inv` at `Ω₀` is also a premise), read with `Value.BelowBotD.persist` along the phase and the walk — to be taken
        from `hinv` once the `sim_inv` field lands (base235; with the Z0 disjunct, without which it
        is FALSE on crate InvFH8 and this statement is vacuous), and P3D at the current walk state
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
        atk-hrb K4), and follow the run's `deref` → `cycle` turns. -/
  | candidate {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
      (hnd : ¬ Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω₁ ∨
        Env.WrapArrivalTrigger D Γ (Γ.endLifetimes Alpha) Ω₀ Ω₁ ∨ Env.LandingTrigger Ω₀ Ω₁)
      (hnoRA : ∀ (i : Nat) (b : BC.Binder) (root : Value) (Q : PathElems),
        Ω₁.bindings[i]? = some (b, root) →
        ¬ Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q) :
      Env.ProgressOpen D (∃ Ω₂, (Env.PostWalkStepW D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧
          Env.WalkRealizeOk D Δ (Γ.endLifetimes Alpha) Ω₁ Ω₂) ∧ Env.WalkLex Ω₂ Ω₁)
  /-- **R-REALIZE-RF: the outermost pending RightForget site is realized by a VML** (round m7, Route
      A′; round m10: only the cases `realizeRFFold` does not cover — an anonymous binding, an
      activated-content anchor, a site path that is no loan spine of the anchor's field (the
      realization is then a chain), or a node `N` that is itself a ⊥ or a VML (`walkNodes N = 0`:
      the VML keeps the whole measure; whether such a site is ever pending is UNKNOWN); round m8:
      the site read at the step's context `Env.hctx Γ' Ω₁`, the binding at `i` of `Ω₁`): a pending
      RightForget site at `Q₀ ++ Q₁` (node `N`, region `ρ`: the data of `Value.SiteRF` with `N`, `ρ`
      named), with no pending RightForget or activation site strictly above it
      (`Value.PendingSiteRA.outermost_m7w3`). Owed (round m9): the walk **write** of `VML(ρ, ρ, N,
      toBC N, [])` at `Q₀ ++ Q₁` (`Env.PostWalkStepW`; `Env.PostWalkStepV`) lowering `Env.WalkLex`
      (by `walkNodes` when the node has no open borrow, `reports/bc3-w3-m7.md` §1.3). Its walk order
      and realization premise are proved (`Env.WalkNoSiteAbove.of_leaf_m9w3` with the size argument
      `Write.not_vml_self_m9w3`; `Env.WalkRealizeOk.of_vml_m9w3`, vacuous: a VML keeps no child), in
      `Env.progress_of_siteRA_m7w3`. Verdict: **TRUE-argued**, modulo the VML leaf's premises not
      given by the site: the value-level `Forgettable … true N` (from the site's BC
      `Forgettable(true, toBC N)`), the frozen-or-hidden `ρ` (R-HRF, TRUE-argued vacuous otherwise),
      `WalkSpineOk` and the gate (as for every leaf). -/
  | realizeRF {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat}
      {b : BC.Binder} {root v : Value} {τ : BC.Ty} {Q₀ Q₁ : PathElems}
      (hb : Ω₁.bindings[i]? = some (b, root)) (hanc : root.TypeAnchor D Q₀ v τ)
      {N : Value} {ρ : Lifetime}
      (hs : ∃ (σ τQ : BC.Ty) (ΑQ : BC.LftSet),
        Value.StructAtD D true v τ Q₁ τQ ∧ Read v Q₁ N ∧
        BC.LftLive (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ρ ∧
        BC.Subtype D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt (some ρ)) ΑQ N.toBC σ ∧
        BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ΑQ true N.toBC ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ΑQ
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) τQ)
      (hout : ∀ Q'' Z, Q₀ ++ Q₁ = Q'' ++ Z → Z ≠ [] →
        ¬ Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q'')
      (hrN : Read root (Q₀ ++ Q₁) N) :
      Env.ProgressOpen D (∃ τ_N out, Env.PostWalkStepW D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ (Ω₁.update i out) ∧
        Write root (Q₀ ++ Q₁) (.virtualMutLoan ρ ρ N τ_N []) out ∧
        Env.WalkLex (Ω₁.update i out) Ω₁ ∧
        ∀ e Z y, ¬ Write N (e :: Z) y (.virtualMutLoan ρ ρ N τ_N []))
  /-- **R-LEAF-SHARED: the obligations every realizing leaf owes** (round m11, w3; gathered from
      `realizeRFFold`, `realizeActDeresFold`, `realizeActArlFold`): a leaf (VML, de-reservation,
      ARL wrap — any node `nd` replacing `u`) written at a loan-spine path `P` of the field `k`
      of the fold at `Q` of a named binding of an outer or current frame, realizing the
      outermost pending RightForget or activation site at `Q ++ field k :: P`. Owed, for the
      rewritten field and root: (G) the gate's crossing fact (`Value.WalkCrossTracked`: a crossed
      mutable borrow of a gated class keeps the typing of its content at its promise), (S)
      `Env.WalkSpineOk` (the hard initial lifetimes of the nodes on forget-free prefixes of the
      path frozen or hidden, at an outer-frame anchor), (U) `Env.CrossedUnburied` (the crossed
      borrows not deep below a ⊥ nor in activated content, at an outer-frame anchor). Verdict:
      **TRUE-argued**, the same as for every walk leaf (`candidate`'s route): (G) by
      `Env.deepCrossFact`, TU for the (O) class and `Call.Env.WrapCrossHAt` for the dead hidden
      slice — not from the leaf's own subtyping, which goes the wrong way (`RL(true) ≤
      RL(false)` gives the old node below the new); (S) from `loans_landed` extended to the hard
      lifetimes of crossed `RL(true)`s (the round-40 obligation); (U) from the globally
      outermost witness (`Value.BelowBotD.outermostGlobal`, CK-7) — at a realization, the
      outermost pending site (`reports/bc3-w3-m11.md` §1). Round m22 (w3): (G) is owed only at
      the **bad crossings** (`Value.WalkCrossBad_m22w3`): a crossing in the good case
      (`Value.DrCrossGood_m19w3`: structural path, good header, no Dead-Right crossing at or
      above it, dead index, at the fold's re-check context) is typed by the new fold's
      well-formedness (`Value.WalkCrossTracked.of_bad_m22w3`, with
      `Value.DrCrossGood_m19w3.hasType`). The bad crossings are the configuration of
      `reports/bc3-inv-drcross-m18.md` (CrossTransfer FALSE at a bad header for DEAD-RIGHT-F);
      for a realizing leaf UNKNOWN, and vacuous if BC Fold is restricted to good headers
      (`reports/bc3-inv-goodheader.md`). (S): `outer_frozen` (`Value.initLfts`) stops at folded
      values and `outer_revealed_covered` gives a forgettable cover, not a frozen-or-hidden
      lifetime, so no existing invariant gives it; (U): none either (the unburied crossings
      come from the global outermost witness, not mechanized). -/
  | leafShared {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
      {root out f' u nd : Value} {Q P : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
      (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
      (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P u) (hwP : Write vs[k] P nd f')
      (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
      (hsite : Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root
        (Q ++ .field k :: P))
      (hout : ∀ Q'' Z, Q ++ .field k :: P = Q'' ++ Z → Z ≠ [] →
        ¬ Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q'') :
      Env.ProgressOpen D
        (Value.WalkCrossBad_m22w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q)
          (Env.WalkGate D (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ i
            root Q) T n αs τs ηs ζ k vs[k] f' P ∧
        Env.WalkSpineOk (Γ.endLifetimes Alpha) Ω₁ i
          (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) ∧
        Env.CrossedUnburied D Ω₁ i root (Q ++ .field k :: P))
  /-- **R-REALIZE-RF-FOLD: the step-local facts of a VML realizing a RightForget site in a field
      of a fold anchor** (round m10, w3; the narrowing of `realizeRF` when the binding is named,
      the site's typing anchor is the field `k` of the folded value at `Q`, and the node `N` is
      not itself a ⊥ or a VML): the leaf `N ↦ VML(ρ, ρ, N, τ_N, [])` at the site path `Q₁`
      (round m16: `τ_N` the site's killed type `σ`; was `toBC N`, whose view's re-check needs
      `toBC N ≤ τ'` unkilled, FALSE in general; on the derivation route `Value.RfRoute_m16w3`
      the case is `realizeRFRoute`, here `hoff`).
      Owed, the premises of `Env.PostWalkStepW.of_vml_m10w3` not given by the site or by the
      walk's invariant (`Env.SimInvariantCore.anchorFacts_m10w3`), when `Q₁` is a loan spine of
      the field (otherwise the site lies below a nested fold, an activated node or a VML and its
      realization is a chain: `realizeRF`): the anchor well formed after, the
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
      general below a nested Dead-Right crossing (#16). -/
  | realizeRFFold {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
      {root out f' N : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
      {τ : BC.Ty} {ρ : Lifetime} (hb : Ω₁.bindings[i]? = some (.named x, root))
      (hQ : root.FoldedSpineAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
      (hs : ∃ (σ τQ : BC.Ty) (ΑQ : BC.LftSet),
        Value.StructAtD D true vs[k] τ Q₁ τQ ∧ Read vs[k] Q₁ N ∧
        BC.LftLive (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ρ ∧
        BC.Subtype D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt (some ρ)) ΑQ N.toBC σ ∧
        BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ΑQ true N.toBC ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ΑQ
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) σ) τQ)
      (hP : vs[k].LoanSpineAlong false Q₁) {τ_N : BC.Ty}
      (hwP : Write vs[k] Q₁ (.virtualMutLoan ρ ρ N τ_N []) f')
      (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
      (hoff : ¬ Value.RfRoute_m16w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k] ζ Q₁ T n αs τs ηs k ρ
        N) :
      Env.ProgressOpen D
        (
        (∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            ∃ τ', Value.StructAtD D true vs[k] (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
              Q₁ (.mutLoan (some (.free ρ)) τ')) ∧
        BC.Subtype D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt (some ρ))
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
            (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k] Q₁)
          N.toBC τ_N ∧
        τ_N.ValidLifetimes (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∧
        (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
          (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) ∧
        (ρ ∈ (Γ.endLifetimes Alpha).frozen ∨
          (ρ ∈ Ω₁.hidden ∧ Ω₁.InsideFoldedHiding ⟨i, Q ++ .field k :: Q₁⟩ ρ)))
  /-- **R-REALIZE-RF-ROUTE: the leaf condition of a VML on the derivation route** (round m16,
      w3): as `realizeRFFold`, on `Value.RfRoute_m16w3` (no fold anchor, a structural site path,
      the field type reading `mut_loan ρ τ_N` there, `N`'s killed typing at the BC index), where
      the VML is `VML(ρ, ρ, N, τ_N, [])` and its killed typing, validity, well-formedness, the
      field's re-check and (round m17) the landing walk's reach of `mut_loan ρ` at `Q₁`
      (`Value.structAtD_of_tf_m17w3`) are proved (`Env.SimInvariantCore.vmlRoute_m16w3`), and
      (round m17) the leaf condition when the fold hides `ρ` (`ρ ∈ ηs`: the fold at `Q` is the
      enclosing hiding fold). Owed: the leaf condition (`ρ` frozen, or hidden by an enclosing
      fold: R-HRF) when `ρ` is not one of the fold's hidden lifetimes (`hρη`; `ρ` is then a
      lifetime of the fold's header, `mem_fieldTypes_lifetimes`). Verdict: **TRUE-argued** for a
      hidden `ρ` (`reports/bc3-inv-p3drest.md` R1: an enclosing fold hides it, or the position is
      below a ⊥); **UNKNOWN** for a visible header lifetime that is not frozen. -/
  | realizeRFRoute {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
      {root N : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {ρ : Lifetime}
      (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
      (hrN : Read vs[k] Q₁ N) (hlive : BC.LftLive (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ρ)
      (hr : Value.RfRoute_m16w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k] none Q₁ T n αs τs ηs k
        ρ N) (hρη : ρ ∉ ηs) :
      Env.ProgressOpen D
        (ρ ∈ (Γ.endLifetimes Alpha).frozen ∨
          (ρ ∈ Ω₁.hidden ∧ Ω₁.InsideFoldedHiding ⟨i, Q ++ .field k :: Q₁⟩ ρ))
  /-- **R-REALIZE-ACT-DERES: the outermost pending activation site, its node's subjects landed,
      is de-reserved** (round m8, the approved dispatch; the step-local half; round m9/m10: only
      when the binding is anonymous, the site's typing anchor is an activated node's content, or
      the site path is no loan spine of the field — otherwise `realizeActDeresFold`): as
      `realizeRF`,
      at an activation site (`Value.SiteAct`: `RL(true)` at `Q₀ ++ Q₁`) whose node's subjects
      (of lifetimes not frozen) are landed and promise-landed (`hland`). Owed: the walk write
      (`Env.PostWalkStepW`) of `RL(false)` with its current future erased at `Q₀ ++ Q₁` in the
      binding `i`, lowering `Env.WalkLex`. Its walk order and realization premise are proved
      (`Env.WalkNoSiteAbove.of_sameChildren_m8w3`, `Env.WalkRealizeOk.of_sameChildren_m8w3`, in
      `Env.progress_of_siteRA_m7w3`). Verdict: **TRUE-argued**: the de-reservation's `Subtype`
      (Subtype-ReservedLoan deactivation) from the site's `filterLe` typing and forgettability,
      the new fold's re-check, `WalkSpineOk` and the gate as for every leaf
      (`Value.RaiseWrap.leafRes`); the measure by `Value.RaiseWrap.counts` (lowers
      `rlFreeCount`, keeps `openMbCount`). -/
  | realizeActDeres {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat}
      {b : BC.Binder} {root v : Value} {τ : BC.Ty} {Q₀ Q₁ : PathElems}
      (hb : Ω₁.bindings[i]? = some (b, root)) (hanc : root.TypeAnchor D Q₀ v τ)
      (hs : Value.SiteAct D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) v τ Q₁)
      (hout : ∀ Q'' Z, Q₀ ++ Q₁ = Q'' ++ Z → Z ≠ [] →
        ¬ Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q'')
      {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
      {vis : Bool} {τs_l : List BC.Ty}
      (hrl : Read root (Q₀ ++ Q₁) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
      (hland : (∀ a, root.LandSubjectAt (Q₀ ++ Q₁) a → a ∉ (Γ.endLifetimes Alpha).frozen →
          root.LandedAt D Ω₁ (Q₀ ++ Q₁) a) ∧
        ∀ (S X : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
          (τ_p_0' τ_p' : BC.Ty) (w : Value) (a : Lifetime), Q₀ ++ Q₁ = S ++ .deref :: X →
          Read root S (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w) → root.ExposedMB D S →
          w.LandSubjectAt X a → a ∉ (Γ.endLifetimes Alpha).frozen →
          Value.PromiseLanded D Ω₁ root S w τ_p' X a) :
      Env.ProgressOpen D (∃ out, Env.PostWalkStepW D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ (Ω₁.update i out) ∧
        Write root (Q₀ ++ Q₁) (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) out ∧
        Env.WalkLex (Ω₁.update i out) Ω₁)
  /-- **R-REALIZE-ACT-DERES-FOLD: the step-local facts of a de-reservation in a field of a fold
      anchor** (round m9, w3; the narrowing of `realizeActDeres` when the binding is named and the
      site's typing anchor is the field `k` of the folded value at `Q` on the folded spine,
      `Value.TypeAnchor`'s first case): the leaf `RL(true) ↦ RL(false)` at the site path `Q₁` of the
      field, the field rewritten `f'` and the root `out`. Owed, the premises of
      `Env.PostWalkStepW.of_deres_m9w3` not given by the site or (round m10) by the walk's invariant
      (`Env.SimInvariantCore.anchorFacts_m10w3`: type arguments valid, the anchor well formed
      before), when `Q₁` is a loan spine of the field (otherwise `realizeActDeres`): the anchor well
      formed after (its re-check); round m11: the deactivation `Subtype` is proved
      (`Env.SimInvariantCore.deresSubtype_m11w3`) from the site's guard at `∅` (`hsv`, `hfv`: the
      dispatch de-reserves only when the guard's index `filterLe(α, ΑQ)` is empty), up to the guard
      type's well-formedness and closedness; round m12: the anchor's well-formedness after is proved
      (`Env.SimInvariantCore.foldWfAfter_m12w3`, the new node's from `deresSubtype_m11w3`) up to the
      field's BC re-check at its declared type (round m11: the gate, spine and unburied facts are
      `leafShared`'s); round m14: the re-check is proved from the field's current typing
      (`Env.ProgressOpen.actRecheck_m14w3`; its escape is `actRecheckEsc`; a Dead-Right
      crossing is dispatched before). Owed:
      the guard type's well-formedness and closedness. Verdict: **TRUE-argued** (the guard is a
      BC type of the derivation's Subtype-ReservedLoan-Left at the reservation). -/
  | realizeActDeresFold {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
      {root out f' : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
      {τ : BC.Ty} (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
      (hs : Value.SiteAct D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) vs[k] τ Q₁)
      {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
      {vis : Bool} {τs_l : List BC.Ty}
      (hrc : Read vs[k] Q₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) {e : BC.Ty}
      (hsv : BC.Subtype D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ v_c.toBC e)
      (hfv : BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ false
        (.mutBorrow none τ_p e))
      (hP : vs[k].LoanSpineAlong false Q₁)
      (hwP : Write vs[k] Q₁ (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) f')
      (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out) :
      Env.ProgressOpen D
        (BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e) ∧
        (BC.Ty.mutBorrow none τ_p e).Closed)
  /-- **R-REALIZE-ACT-ARL-FOLD: the step-local facts of the ARL wrap realizing an activation site
      in a field of a fold anchor** (round m10, w3; round m13: the leaf fixed and its subtyping
      proved). The binding is named, the anchor is the field `k` of the fold at `Q`, the site
      path `Q₁` is a loan spine of it, and the wrap is `ARL(∅, τ_p, e, β, L, RL(true, …))` with
      `L` the reservation's latest future and `&∅ mut(τ_p | e)` the site's activation guard
      (round m14; was `ARL(∅, L, L, β, L, …)`) (`Env.SimInvariantCore.arlLeaf_m13w3`:
      Subtype-ActivatedReservedLoan-Right over BC's Trans of Subtype-ReservedLoan and
      Subtype-ReservedLoan-Activate). Round m14: the field's re-check is proved from the field's
      current typing (`Env.ProgressOpen.actRecheck_m14w3`, escapes `actRecheckEsc`,
      the Dead-Right dispatch), `L`'s well-formedness from the reservation's, `Compat τ_p e` and
      `e`'s
      well-formedness from the guard's (`guard_facts_m14w3`); and the case on the derivation
      route (`Value.ArlRoute_m14w3`: the field's own guard, the index matched) is
      `realizeActArlRoute`: here off the route (`hoff`: a fold anchor `ζ`, a site path through a
      value-level loan or a conditional, or no Subtype-ReservedLoan-Left premises at the BC index —
      a Subtype-SharedLoan-Right on the chain, an escape of `actRecheckEsc`), the
      site's guard is used. Owed: the content's typing
      `toBC v_c ≤ e` at `filterLe(α, Α)` for the reservation's own index `Α` (the site gives it at
      its existential index `ΑQ`), `Compat e L`, the guard type's well-formedness and closedness,
      `e` valid (`τ_p`'s, `L`'s and `β`'s validity proved, `Env.SimInvariantCore.resValid_m14w3`;
      round m15: the ARL leaf needs `β` valid, no longer live).
      Verdict: **TRUE-argued** for `Compat e L` (from `Compat (toBC v_c) e`,
      `Compat (toBC v_c) τ_p`, `Compat τ_p τ_f`) and the guard (as `realizeActDeresFold`);
      **UNKNOWN** for `e` valid and for the content's index off the
      route (`ΑQ` is the site's derivation's index, which no lemma relates to the LLBCα index `Α`;
      `reports/bc3-w3-m14.md` §3). History: round m12 found the leaf unsatisfiable
      under `LftLiveOpt α'` (kernel-checked m13, `Subtype.arlLiveSrc_back_m13w3`); fixed by
      `LftValid α'`. -/
  | realizeActArlFold {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
      {root : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
      {τ : BC.Ty} (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
      (hs : Value.SiteAct D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) vs[k] τ Q₁)
      {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
      {vis : Bool} {τs_l : List BC.Ty}
      (hrc : Read vs[k] Q₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) {e : BC.Ty}
      (hfv : BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ false
        (.mutBorrow none τ_p e))
      (hP : vs[k].LoanSpineAlong false Q₁)
      (hoff : ¬ Value.ArlRoute_m14w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k] ζ Q₁ α τ_p v_c
        (latestFuture τ_f τs_l)) :
      Env.ProgressOpen D
        (BC.Subtype D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α
            (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
              (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k] Q₁))
          v_c.toBC e ∧
        BC.Compat D e (latestFuture τ_f τs_l) ∧
        BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e) ∧
        (BC.Ty.mutBorrow none τ_p e).Closed ∧
        e.ValidLifetimes (Env.hctx (Γ.endLifetimes Alpha) Ω₁))
  /-- **R-REALIZE-ACT-ARL-ROUTE: the validity facts of the ARL wrap on the derivation route**
      (round m14, w3): as `realizeActArlFold`, on `Value.ArlRoute_m14w3` (no fold anchor, a
      structural site path, the field's own Subtype-ReservedLoan-Left at the BC index with guard
      `e`), where the content's typing at the reservation's index, `Compat e L`, `Compat τ_p e` and
      `e`'s well-formedness are proved (`Env.SimInvariantCore.arlRoute_m14w3`), `τ_p`'s and `L`'s
      validity, `β`'s (round m15) (`Env.SimInvariantCore.resValid_m14w3`). Owed: `e` valid.
      Verdict: **UNKNOWN** (a type of the field's derivation). -/
  | realizeActArlRoute {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
      {root : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
      {τ : BC.Ty} (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
      (hs : Value.SiteAct D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) vs[k] τ Q₁)
      {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
      {vis : Bool} {τs_l : List BC.Ty}
      (hrc : Read vs[k] Q₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) (hz : ζ = none)
      (hS : vs[k].StructAlong Q₁) {e : BC.Ty}
      (hd : ResLeftData_m14w3 D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
        (BC.Ty.alphaS (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q)
          vs[k].toBC (PathElems.toBCS Q₁)) α τ_p v_c.toBC (latestFuture τ_f τs_l) e) :
      Env.ProgressOpen D
        (e.ValidLifetimes (Env.hctx (Γ.endLifetimes Alpha) Ω₁))
  /-- **R-ACT-RECHECK-ESC: the field re-check of a reservation's realization off the structural
      route** (round m14, w3): in the field `k` of a fold anchor, a live reservation at a loan-spine
      path `Q₁` is replaced by a node `u` whose view is below every target of the flipped view
      `mut_loan β L` (`H`: the de-reservation, `deres_recheckH_m14w3`; the ARL wrap,
      `arl_recheckH_m14w3`), and the route of `Env.ProgressOpen.actRecheck_m14w3` escapes (`hesc`):
      `Q₁` crosses a value-level loan or a conditional (not `Value.StructAlong`), the field type
      leaves the structural heads above the end of `Q₁` at a node that is no ADT type (a
      type-level loan layer, a conditional, a ⊥) — round m15: an ADT type over a constructed value
      is inverted through Subtype-Cons-Adt (`structPathC_inv_m15w3`), its nested escapes
      (`StructPathEscC_m15w3`, including a Dead-Right crossing inside an ADT-typed field) are
      here —, or the reservation's typing is no chain of right rules over
      Subtype-ReservedLoan-Left (`ResLoanNodeEsc_m14w3`: the target keeps a reserved-loan type,
      or a forgettability rule types the reservation). Owed: the re-check of the rewritten field
      at its declared type. Verdict: **TRUE-argued** for the value-level loan steps
      (Subtype-SharedLoan-Subsumed, -Dead-Left and Subtype-MutableLoan-Dead-Left are congruences
      on the content); **FALSE in general** for a nested Dead-Right crossing (#16, as
      `deadRightAnchored`); **UNKNOWN** for a type-level loan layer and the forgettability escapes;
      possibly **FALSE**
      when the target keeps the reserved-loan type (a type argument of the fold instantiated by
      it: the realized view `mut_loan β L` / `res_loan(∅, …)` is no longer below it; the walk
      would have to raise the header). -/
  | actRecheckEsc {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
      {root u f' : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
      (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
      {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
      {vis : Bool} {τs_l : List BC.Ty}
      (hP : vs[k].LoanSpineAlong false Q₁)
      (hrc : Read vs[k] Q₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
      (H : ∀ Α' Y, BC.SubtypeTF D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt ζ) Α'
        (.mutLoan β (latestFuture τ_f τs_l)) Y →
        BC.SubtypeTF D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt ζ) Α' u.toBC Y)
      (hwP : Write vs[k] Q₁ u f') {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
      (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
      (hesc : ¬ vs[k].StructAlong Q₁ ∨
        StructPathEscC_m15w3 D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt ζ)
          vs[k].toBC (PathElems.toBCS Q₁) ∨
        ResLoanNodeEsc_m14w3 D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt ζ)
          (.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs_l))) :
      Env.ProgressOpen D
        (BC.Subtype D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt ζ)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
  /-- **R-DR-ANCHORED: a Dead-Right crossing above a pending site in an anchored fold**
      (round m16, w3; replaces `actRecheckDR`, deleted): the outermost pending RightForget or
      activation site lies, along a structural path, in a field of a fold anchored at
      `ζ = some z`, whose field typing (at `kill ζ`) crosses a mutable borrow `C` related only by
      Subtype-MutableBorrow-Dead-Right. Realizing the site would owe a re-check through the
      crossing, FALSE in general (#16); the dispatch does not realize it. Owed: a walk step
      lowering the measure. Verdict: **TRUE-argued** when the crossing's region `β` is dead in
      the walk's context (unkilled): an anchored DEAD-RIGHT-F (`C ↦ DMB(β, …, some C)`, its leaf
      LLBCα Subtype-MutableBorrow-Dead-Right at the unkilled context, the field's re-check at
      `kill ζ` reflexive at the node and congruent above, `openMbCount` lowered — w1's
      `Env.FoldDeadRightAt` with `kill ζ` in the re-check; w1's step fixes `ζ = none` only because
      its re-check reads the unkilled context); **UNKNOWN** when `β` is dead only under `kill ζ`
      (`β ≤ ζ`, `ζ` live): a dead borrow at a live `β` is ill-formed (`Value.WellFormed` of
      `deadMutBorrow`), so the crossing can only be rewritten after `ζ` ends. Round m17: the
      owed step is under the walk order when it is a DEAD-RIGHT-F (`Env.PostWalkStep`); the
      site's outermost-ness `hout` is given (the crossing lies at a prefix of `Q₁`, as in
      `Env.progress_deadRight_m15w3`). -/
  | deadRightAnchored {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
      {root : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
      (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
      (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hk : k < vs.length)
      (hS : vs[k].StructAlong Q₁) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
      (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (hz : ζ ≠ none)
      (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt ζ)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁))
      (hout : ∀ Q'' Z, Q ++ .field k :: Q₁ = Q'' ++ Z → Z ≠ [] →
        ¬ Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q'') :
      Env.ProgressOpen D (∃ Ω₂, Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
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
      which was not constructed. -/
  | deadRightUngated {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {Ω₂ : Env}
      (hfd : Env.FoldDeadRightAt D Δ (Γ.endLifetimes Alpha) i Ω₁ Ω₂)
      (hng : ¬ Env.DrStepGated_m20w3 D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ i Ω₂) :
      Env.ProgressOpen D (∃ Ω₃, Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₃ ∧ Env.WalkLex Ω₃ Ω₁)
  /-- **R-REALIZE-ACT-ARL: the outermost pending activation site whose node holds an unlanded
      subject is ARL-wrapped** (round m8, the approved dispatch; round m10: only the cases
      `realizeActArlFold` does not cover — anonymous binding, activated-content anchor, or a site
      path that is no loan spine of the field; round m12 found the ARL leaf unsatisfiable under
      `LftLiveOpt α'`, kernel-checked m13 (`Subtype.not_arl_live_m13w3`) and fixed by `LftValid
      α'`): as `realizeActDeres`, the node's subjects not all landed. Owed (round m9): the walk
      **write** ARL-wrapping the node (`Env.PostWalkStepW`; `Env.PostWalkStepA`: `ARL(α', τ_p',
      τ_c', β', X, RL(true))`; its content is then activated content, landed by
      `Value.InArlArbContent`); its walk order and realization premise are proved
      (`Env.WalkNoSiteAbove.of_leaf_m9w3`, `Env.WalkRealizeOk.of_leaf_m9w3` with
      `Write.not_arl_of_resLoan_m9w3`, `Value.arl_not_sameChildren_m9w3`). It lowers `Env.WalkLex`
      (`rlFreeCount`, `Value.RaiseWrap.counts`). Verdict: **TRUE-argued** (the wrap's region `α' =
      ∅`, live `β'` from the site, `HoldsLiveResW` of the `RL(true)` node, the gate and
      `WalkSpineOk` as for every leaf). -/
  | realizeActArl {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat}
      {b : BC.Binder} {root v : Value} {τ : BC.Ty} {Q₀ Q₁ : PathElems}
      (hb : Ω₁.bindings[i]? = some (b, root)) (hanc : root.TypeAnchor D Q₀ v τ)
      (hs : Value.SiteAct D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) v τ Q₁)
      (hout : ∀ Q'' Z, Q₀ ++ Q₁ = Q'' ++ Z → Z ≠ [] →
        ¬ Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q'')
      {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
      {vis : Bool} {τs_l : List BC.Ty}
      (hrl : Read root (Q₀ ++ Q₁) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) :
      Env.ProgressOpen D (∃ (α' β' : Option Lifetime) (τ_p' τ_c' X : BC.Ty) (out : Value),
        Env.PostWalkStepW D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁
          (Ω₁.update i out) ∧
        Write root (Q₀ ++ Q₁) (.activatedResLoan α' τ_p' τ_c' β' X
          (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) out ∧
        Env.WalkLex (Ω₁.update i out) Ω₁)
  /-- **R-DEADSITE-LANDED: at the walk's end, the subjects owed only by Dead-Right or
      dead-borrow-type sites are landed** (round m8, w3; the obligation moved out of the
      walk's trigger T4 by the approved restriction of `Env.NoPendingSubject` to RightForget and
      activation sites). At a state `Ω_w` reached by the walk where it is done (`Env.WrapDone`, no
      arrival or landing trigger, `Env.NoPendingSubject`), `Env.DeadSitesLanded`. Consumer: the
      full `Env.P3DK` at the walk's end (`Env.P3DNext.done_m8w3` in `Env.postPhaseWalk_kit`; its
      only caller, `Call/Framing/Refinement/MetadataChoice.lean`, currently discards that
      conjunct). No walk step realizes these sites: an ARL wrap needs a live `α'`, `Value.SiteDR`
      has it dead; w4's WRAP-DR (`Env.ExitWrapDRStep`) is an exit-walk step rewriting a mutable
      borrow, not this node. Verdict: **UNKNOWN** (`reports/bc3-inv-deadright.md`;
      `reports/bc3-w3-m8.md` §1). -/
  | deadSiteLanded {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
      {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω_w : Env}
      (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω_w)
      (hdone : Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω_w)
      (harr : Env.WrapDoneArrivals D Γ (Γ.endLifetimes Alpha) Ω₀ Ω_w)
      (hnl : ¬ Env.LandingTrigger Ω₀ Ω_w)
      (hnp : Env.NoPendingSubject D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live)
        (fun _ => Γ.frozen) Ω_w) :
      Env.ProgressOpen D (Env.DeadSitesLanded D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live)
        (fun _ => Γ.frozen) Ω_w)
  /-- **F-a1's release, walk half, per step** (round m41, w3; the pending twin of
      `Env.WalkOpen.walkKillCarry`): a walk step carries the caller kill-steps with pending
      positions `Pd` to some `Pd'`, and keeps the landing invariant. Route: at a landing wrap
      (OWRAP-L leaf / WRAP-V VML, the StructAtL ⊥-wrap) `Call.Env.KillStepsOutsideP.vmlWrite` /
      `.botWrite` — the subjects below it are released (no longer IFNH, below a forgettability
      source no later walk step removes), their positions one `loan`/`bot` down; elsewhere
      `write_lower`, positions kept. The invariant: a released subject stays released (the walk
      creates no fold and removes no VML or `⊥`), a subject below a slot stays below it (the walk
      writes no loan back, and nothing strictly above a slot that it does not wrap — a wrap above
      a slot releases every subject below it). Verdict: **TRUE-argued** (the carry as
      `walkKillCarry`'s, medium; the invariant's preservation per walk kind as above). Round m50:
      the hypothesis `hP3` is P3-X (`Env.TrackedUncrossableX`). -/
  | walkStepQ_m41w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}
      (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
      (h : Env.PostWalkStep D Δ Γ Tr Ω Ω') {L Φ : Nat → Finset Lifetime}
      (hP3 : Env.TrackedUncrossableX D L Φ Ω) (Ξ : BC.LftCtx) {Ω₀ : Env}
      {Pd : Nat → Path → Prop} (hLI : Env.PendingLandedInv_m41w3 Ω₀ Ω Pd) :
      Env.ProgressOpen D (∃ Pd' : Nat → Path → Prop,
        Call.Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ Ω' Pd Pd' ∧ Env.PendingLandedInv_m41w3 Ω₀ Ω' Pd')

/-- TODO(selfref): **the open cases of the walk's progress** (`Env.ProgressOpen`, round m7; the
    former `Env.postWalk_progress_TODO`): the walk's progress' only open obligation. Round m33
    (w2): also F-a1's release of the run's pending landed subjects (`pendingReleaseM33`,
    TRUE-argued; round m40, w3: narrowed to the walk's pending carry and landing,
    `pendingWalkM40`; round m41, w3: split into the run half `pendingRunLanded_m41w3` and the per-step
    `walkStepQ_m41w3`, both TRUE-argued, m43–m47; (N1) dropped, m47; round m49, w3: the run half
    is proved, `Call.Env.pendingRunLanded_m49w3` in `MetadataChoice.lean`, and the constructor is
    gone). -/
theorem Env.ProgressOpen.residue_TODO {p : Prop} (h : Env.ProgressOpen D p) : p := by
  sorry

/-- **The field re-check of a reservation's realization** (round m14, w3; the shared step `hre`
    of `realizeActDeresFold` and `realizeActArlFold`): recomputed from the field's current typing
    by `Value.WellFormed.resRecheck_m14w3` (the field's typing inverted along the structural path
    to the reservation's, a chain of right rules over Subtype-ReservedLoan-Left, rebuilt with the
    realized node `u`, `H`); the escape is `actRecheckEsc` (a Dead-Right crossing is dispatched
    before: DEAD-RIGHT-F or
    `deadRightAnchored`, `hnDR`). The site's typing
    (and its existential index) is not used. -/
theorem Env.ProgressOpen.actRecheck_m14w3 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
    {root u f' : Value} {Q Q₁ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
    {vis : Bool} {τs_l : List BC.Ty}
    (hP : vs[k].LoanSpineAlong false Q₁)
    (hrc : Read vs[k] Q₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (H : ∀ Α' Y, BC.SubtypeTF D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt ζ) Α'
      (.mutLoan β (latestFuture τ_f τs_l)) Y →
      BC.SubtypeTF D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt ζ) Α' u.toBC Y)
    (hwP : Write vs[k] Q₁ u f')
    (hnDR : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        vs[k].StructAlong Q₁ →
        ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt ζ)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁)) :
    ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt ζ)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  intro T_d hT hk'
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hD : D.WellFormed := (hcons ▸ hc.core.wellFormedAndLive).declsWf
  obtain ⟨-, hwfK⟩ := hc.anchorFacts_m10w3 hb hQ hrK
  by_cases hS : vs[k].StructAlong Q₁
  · rcases hwfK.resRecheck_m14w3 hD hk hS hrc H hT hk' with h | h | h | h
    · exact h f' hwP
    · exact Env.ProgressOpen.residue_TODO
        (.actRecheckEsc hpp hk hb hQ hrK hP hrc H hwP hT hk' (.inr (.inl h)))
    · exact absurd h (hnDR T_d hT hk' hS)
    · exact Env.ProgressOpen.residue_TODO
        (.actRecheckEsc hpp hk hb hQ hrK hP hrc H hwP hT hk' (.inr (.inr h)))
  · exact Env.ProgressOpen.residue_TODO
      (.actRecheckEsc hpp hk hb hQ hrK hP hrc H hwP hT hk' (.inl hS))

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
    ∃ out P₁ R, P = P₁ ++ R ∧ Env.FoldDeadRightAt D Δ Γ i Ω (Ω.update i out) ∧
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
      hτ'pv, hτ'cv, hτ'cv, halN⟩, hre, rfl⟩, ℓ, α₀, α', τ_p_0, τ_p', w, β, τ'_p, τ'_c, hrAll,
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK⟩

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
    the crossing lies at a prefix of the site path (`Env.FoldDeadRightAt.of_deadRightAlongP_m17w3`),
    so the step is under the walk order when the site is the outermost one (`hout`). -/
theorem Env.progress_deadRight_m15w3 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx}
    {Ω₁ : Env} (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {x : String}
    {root : Value} {Q Q₁ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    (hb : Ω₁.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hS : vs[k].StructAlong Q₁) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
      (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁))
    (hout : ∀ Q'' Z, Q ++ .field k :: Q₁ = Q'' ++ Z → Z ≠ [] →
      ¬ Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q'') :
    ∃ Ω₂, Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  obtain ⟨out, P₁, R, rfl, hfd, ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, hrC, hwC⟩ :=
    Env.FoldDeadRightAt.of_deadRightAlongP_m17w3 (hcons ▸ hc.core.wellFormedAndLive)
      hc.hiddenWf hb hQ hrK hk hS hT hk' hdr
  have hNS := Env.WalkNoSiteAbove.of_leaf_m9w3 hb hwC hrC
    (fun _ _ _ => Write.not_dmb_of_mutBorrow_m17w3) fun Q'' Z hW hZ =>
      hout Q'' (Z ++ R) (by rw [← List.append_assoc, ← hW]; simp) (by simp [hZ])
  by_cases hG : Env.DrStepGated_m20w3 D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ i (Ω₁.update i out)
  · exact ⟨_, .inr ⟨⟨i, hfd, hG⟩, hNS⟩, hfd.walkLex_m15w3⟩
  · exact Env.ProgressOpen.residue_TODO (.deadRightUngated hpp hfd hG)

/-- **A pending RightForget or activation site makes progress** (round m7; round m8): its
    outermost one on the path is realized — a RightForget site by a VML (`realizeRF`), an
    activation site by a de-reservation when its node's subjects are landed (`realizeActDeres`,
    the walk order and the realization premise proved here), by an ARL wrap otherwise
    (`realizeActArl`). -/
theorem Env.progress_of_siteRA_m7w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
    (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {b : BC.Binder}
    {root : Value} {Q : PathElems} (hb : Ω₁.bindings[i]? = some (b, root))
    (hs : Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q) :
    ∃ Ω₂, Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  classical
  obtain ⟨Q', -, ⟨Q₀, Q₁, v, τ, rfl, hanc, hs'⟩, hout⟩ := hs.outermost_m7w3
  by_cases hDR : ∃ (x : String) (Qf : PathElems) (T : String) (n : Nat)
      (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
      (T_d : BC.TypeDecl),
      b = .named x ∧ Q₀ = Qf ++ [.field k] ∧ root.FoldedSpineAlong Qf ∧
      Read root Qf (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k].StructAlong Q₁ ∧
      D.HasTypeDecl T T_d ∧ ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.SubtypeTF.DeadRightAlong D Δ.toBC ((Env.hctx (Γ.endLifetimes Alpha) Ω₁).killOpt ζ)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf) vs[k].toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁)
  · obtain ⟨x, Qf, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, T_d, rfl, rfl, hQf, hrK, hS, hT, hk',
      hdr⟩ := hDR
    by_cases hz : ζ = none
    · subst hz
      exact Env.progress_deadRight_m15w3 hpp hb hQf hrK hk hS hT hk' hdr
        fun Q'' Z h => hout Q'' Z (by simpa using h)
    · exact Env.ProgressOpen.residue_TODO
        (.deadRightAnchored hpp hb hQf hrK hk hS hT hk' hz hdr
          fun Q'' Z h => hout Q'' Z (by simpa using h))
  rcases hs' with hs' | hs'
  · obtain ⟨N, ρ, σ, τQ, ΑQ, h₁, hrN, h₃, h₄, h₅, h₆⟩ := hs'
    obtain ⟨-, -, hrQ, -⟩ := id hanc
    have hrN' := hrQ.append hrN
    have hrf : ∃ τ_N out, Env.PostWalkStepW D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ (Ω₁.update i out) ∧
        Write root (Q₀ ++ Q₁) (.virtualMutLoan ρ ρ N τ_N []) out ∧
        Env.WalkLex (Ω₁.update i out) Ω₁ ∧
        ∀ e Z y, ¬ Write N (e :: Z) y (.virtualMutLoan ρ ρ N τ_N []) := by
      obtain ⟨Qf, hQf, hrv₀, hcase⟩ := id hanc
      by_cases hN : 0 < N.walkNodes
      · have hnot : ∀ τ_N e Z y, ¬ Write N (e :: Z) y (.virtualMutLoan ρ ρ N τ_N []) :=
          fun _ _ _ _ h => Write.not_vml_self_m9w3 (fun _ _ _ _ _ he => by
            subst he
            simp [Value.walkNodes] at hN) h
        rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, -, -⟩ | hcase
        · cases b with
          | named x =>
              obtain ⟨m, hm, hrest⟩ := Read.split hrv₀
              obtain rfl := Read.det hm hrK
              obtain ⟨c, hc, hrc₀⟩ := Read.cons_iff.mp hrest
              obtain rfl := Read.det hrc₀ (.base rfl rfl)
              simp only [Value.childAt] at hc
              obtain ⟨hk, hvk⟩ := List.getElem?_eq_some_iff.mp hc
              subst hvk
              have hsiteF : Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root
                  (Qf ++ .field k :: Q₁) :=
                ⟨Qf ++ [.field k], Q₁, vs[k], τ, by simp, hanc,
                  .inl ⟨N, ρ, σ, τQ, ΑQ, h₁, hrN, h₃, h₄, h₅, h₆⟩⟩
              have houtF : ∀ Q'' Z, Qf ++ .field k :: Q₁ = Q'' ++ Z → Z ≠ [] →
                  ¬ Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q'' :=
                fun Q'' Z h => hout Q'' Z (by simpa using h)
              have hc' := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              obtain ⟨hvl, hwfK⟩ := hc'.anchorFacts_m10w3 hb hQf hrK
              by_cases hP : vs[k].LoanSpineAlong false Q₁
              swap
              · exact Env.ProgressOpen.residue_TODO
                  (.realizeRF hpp hb hanc ⟨σ, τQ, ΑQ, h₁, hrN, h₃, h₄, h₅, h₆⟩ hout hrN')
              have hforg := hc'.forgettableAt_m11w3 hk hb hQf hrK hP hrN h₅
              by_cases hr : Value.RfRoute_m16w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
                  (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf) vs[k] ζ Q₁
                  T n αs τs ηs k ρ N
              · have hr' := hr
                obtain ⟨rfl, hS, τ_N, hτ, hkf⟩ := hr
                obtain ⟨f', hwP⟩ := read_write_exists hrN (.virtualMutLoan ρ ρ N τ_N [])
                obtain ⟨out, hwK⟩ := read_write_exists hrK
                  (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
                have hnDR : ∀ T_d, D.HasTypeDecl T T_d →
                    ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
                      ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
                        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf) vs[k].toBC
                        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
                        (PathElems.toBCS Q₁) :=
                  fun T_d hT hk' hdr => hDR ⟨x, Qf, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, T_d,
                    rfl, rfl, hQf, hrK, hS, hT, hk', hdr⟩
                obtain ⟨hkill, hτal, hbwf, hre, hst⟩ :=
                  hc'.vmlRoute_m16w3 hk hb hQf hrK hS hrN hτ hkf hnDR hforg hwP
                have hwfK' := hc'.foldWfAfter_m12w3 hk hb hQf hrK hP hrN hwP
                  (fun _ => .virtualMutLoanRight rfl rfl h₃ (.refl rfl) hforg hkill trivial)
                  hbwf hre
                obtain ⟨hbad, hspine, hunb⟩ := Env.ProgressOpen.residue_TODO
                  (.leafShared hpp hk hb hQf hrK hP hrN hwP hwK hsiteF houtF)
                have hleaf : ρ ∈ (Γ.endLifetimes Alpha).frozen ∨ (ρ ∈ Ω₁.hidden ∧
                    Ω₁.InsideFoldedHiding ⟨i, Qf ++ .field k :: Q₁⟩ ρ) := by
                  by_cases hρη : ρ ∈ ηs
                  · have hl : Ω₁.lookup i = some root := by simp [Env.lookup, hb]
                    exact .inr ⟨(EnvRead.base (π := ⟨i, Qf⟩) hl hrK).hidden_subset ρ
                      (by simp [Value.hidden, hρη]),
                      ⟨⟨i, Qf⟩, .field k, Q₁, T, n, _, τs, vs, ηs, none, φ, rfl, rfl,
                        .base hl hrK, hρη⟩⟩
                  · exact Env.ProgressOpen.residue_TODO
                      (.realizeRFRoute hpp hk hb hQf hrK hrN h₃ hr' hρη)
                have hcr := Value.WalkCrossTracked.of_bad_m22w3
                  (hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).core.wellFormedAndLive.declsWf hk hwfK' hbad
                obtain ⟨hW, hlt⟩ := Env.PostWalkStepW.of_vml_m10w3 hk hb hQf hrK hvl hwfK hP hrN
                  hwP hst h₃ hforg hkill hτal hwfK' hcr hleaf hspine hunb hwK hN
                refine ⟨τ_N, out, hW, ?_, hlt, hnot τ_N⟩
                have hw := Write.append hrK
                  (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
                simpa using hw
              · obtain ⟨f', hwP⟩ := read_write_exists hrN (.virtualMutLoan ρ ρ N σ [])
                obtain ⟨out, hwK⟩ := read_write_exists hrK
                  (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
                obtain ⟨hbad, hspine, hunb⟩ := Env.ProgressOpen.residue_TODO
                  (.leafShared hpp hk hb hQf hrK hP hrN hwP hwK hsiteF houtF)
                obtain ⟨hst, hkill, hτal, hwfK', hleaf⟩ :=
                  Env.ProgressOpen.residue_TODO (.realizeRFFold hpp hk hb hQf hrK
                    ⟨σ, τQ, ΑQ, h₁, hrN, h₃, h₄, h₅, h₆⟩ hP hwP hwK hr)
                have hcr := Value.WalkCrossTracked.of_bad_m22w3
                  (hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).core.wellFormedAndLive.declsWf hk hwfK' hbad
                obtain ⟨hW, hlt⟩ := Env.PostWalkStepW.of_vml_m10w3 hk hb hQf hrK hvl hwfK hP hrN
                  hwP hst h₃ hforg hkill hτal hwfK' hcr hleaf hspine hunb hwK hN
                refine ⟨σ, out, hW, ?_, hlt, hnot σ⟩
                have hw := Write.append hrK
                  (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
                simpa using hw
          | anon =>
              exact Env.ProgressOpen.residue_TODO
                (.realizeRF hpp hb hanc ⟨σ, τQ, ΑQ, h₁, hrN, h₃, h₄, h₅, h₆⟩ hout hrN')
        · exact Env.ProgressOpen.residue_TODO
            (.realizeRF hpp hb hanc ⟨σ, τQ, ΑQ, h₁, hrN, h₃, h₄, h₅, h₆⟩ hout hrN')
      · exact Env.ProgressOpen.residue_TODO
          (.realizeRF hpp hb hanc ⟨σ, τQ, ΑQ, h₁, hrN, h₃, h₄, h₅, h₆⟩ hout hrN')
    obtain ⟨τ_N, out, hW, hwr, hlt, hnot⟩ := hrf
    exact ⟨_, .inl ⟨hW, Env.WalkNoSiteAbove.of_leaf_m9w3 hb hwr hrN' hnot hout,
      Env.WalkRealizeOk.of_vml_m9w3 hb hwr hrN' hnot⟩, hlt⟩
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e, ΑQ, -, hrv, hsv, hfv, -⟩ := id hs'
  obtain ⟨-, -, hrQ, -⟩ := id hanc
  have hrl := hrQ.append hrv
  have hARL : ∃ Ω₂, Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
    have harl : ∃ (α' β' : Option Lifetime) (τ_p' τ_c' X : BC.Ty) (out : Value),
        Env.PostWalkStepW D Δ (Γ.endLifetimes Alpha) (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁
          (Ω₁.update i out) ∧
        Write root (Q₀ ++ Q₁) (.activatedResLoan α' τ_p' τ_c' β' X
          (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) out ∧
        Env.WalkLex (Ω₁.update i out) Ω₁ := by
      obtain ⟨Qf, hQf, hrv₀, hcase⟩ := id hanc
      rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, -, -⟩ | hcase
      · cases b with
        | named x =>
            obtain ⟨m, hm, hrest⟩ := Read.split hrv₀
            obtain rfl := Read.det hm hrK
            obtain ⟨c, hc, hrc₀⟩ := Read.cons_iff.mp hrest
            obtain rfl := Read.det hrc₀ (.base rfl rfl)
            simp only [Value.childAt] at hc
            obtain ⟨hk, hvk⟩ := List.getElem?_eq_some_iff.mp hc
            subst hvk
            have hsiteF : Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root
                (Qf ++ .field k :: Q₁) :=
              ⟨Qf ++ [.field k], Q₁, vs[k], τ, by simp, hanc, .inr hs'⟩
            have houtF : ∀ Q'' Z, Qf ++ .field k :: Q₁ = Q'' ++ Z → Z ≠ [] →
                ¬ Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q'' :=
              fun Q'' Z h => hout Q'' Z (by simpa using h)
            have hrc : Read vs[k] Q₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) := hrv
            by_cases hP : vs[k].LoanSpineAlong false Q₁
            swap
            · exact Env.ProgressOpen.residue_TODO (.realizeActArl hpp hb hanc hs' hout hrl)
            obtain ⟨hvl, hwfK⟩ :=
              (hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).anchorFacts_m10w3 hb hQf hrK
            have hc := hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            have hcons : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
            have hD : D.WellFormed := (hcons ▸ hc.core.wellFormedAndLive).declsWf
            obtain ⟨hvp, hvL, hβ⟩ := hc.resValid_m14w3 hk hb hrK hrc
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
              by_cases hr : Value.ArlRoute_m14w3 D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁)
                  (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ root Qf) vs[k] ζ Q₁ α
                  τ_p v_c
                  (latestFuture τ_f τs_l)
              · obtain ⟨hz, hS, e', hd⟩ := hr
                obtain ⟨hcont, hcomp, hpe, hwe⟩ := hc.arlRoute_m14w3 hk hb hQf hrK hS hrc hd
                have hve := Env.ProgressOpen.residue_TODO
                  (.realizeActArlRoute hpp hk hb hQf hrK hs' hrc hz hS hd)
                exact ⟨e', hcont, hd.2.2.2.2, hcomp, hpe, hwe, hve⟩
              · obtain ⟨hcont, hcomp, hwm, hcl, hve⟩ := Env.ProgressOpen.residue_TODO
                  (.realizeActArlFold hpp hk hb hQf hrK hs' hrc hfv hP hr)
                obtain ⟨hwe, hpe⟩ := guard_facts_m14w3 hD hwm hcl hfv
                exact ⟨e, hcont, hfv, hcomp, hpe, hwe, hve⟩
            obtain ⟨hsub, hxwf, hwp⟩ := hc.arlLeaf_m13w3 hk hb hQf hrK hP hrc hcont hfv' hcomp
              hpe hwe
            obtain ⟨f', hwP⟩ := read_write_exists hrc (.activatedResLoan none τ_p e' β
              (latestFuture τ_f τs_l) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
            obtain ⟨out, hwK⟩ := read_write_exists hrK
              (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
            have hreF := Env.ProgressOpen.actRecheck_m14w3 hpp hk hb hQf hrK hP hrc
              (arl_recheckH_m14w3 hpe hcomp (BC.Forgettable.mono (BC.Ctx.Le.kill_self _ ζ) hfv')
                hwp) hwP (fun T_d hT hk' hS hdr => hDR ⟨x, Qf, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k,
                hk, T_d, rfl,
                rfl, hQf, hrK, hS, hT, hk', hdr⟩)
            have hwfK' := (hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).foldWfAfter_m12w3 hk hb hQf
              hrK hP hrc hwP hsub hxwf hreF
            obtain ⟨hbad, hspine, hunb⟩ := Env.ProgressOpen.residue_TODO
              (.leafShared hpp hk hb hQf hrK hP hrc hwP hwK hsiteF houtF)
            have hcr := Value.WalkCrossTracked.of_bad_m22w3
              (hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).core.wellFormedAndLive.declsWf hk hwfK' hbad
            obtain ⟨hW, hlt⟩ := Env.PostWalkStepW.of_arl_m10w3 hk hb hQf hrK hvl hwfK hP hrc hwP
              (fun Λ _ => hsub Λ) ⟨.inl rfl, hβ, hvp, hve, hvL⟩ hwfK' trivial hcr hspine hunb
              hwK
            refine ⟨none, β, τ_p, e', latestFuture τ_f τs_l, out, hW, ?_, hlt⟩
            have hw := Write.append hrK
              (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
            simpa using hw
        | anon => exact Env.ProgressOpen.residue_TODO (.realizeActArl hpp hb hanc hs' hout hrl)
      · exact Env.ProgressOpen.residue_TODO (.realizeActArl hpp hb hanc hs' hout hrl)
    obtain ⟨α', β', τ_p', τ_c', X, out, hW, hwr, hlt⟩ := harl
    have hnot : ∀ e Z y, ¬ Write (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (e :: Z) y
        (.activatedResLoan α' τ_p' τ_c' β' X (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) :=
      fun _ _ _ h => Write.not_arl_of_resLoan_m9w3 h
    exact ⟨_, .inl ⟨hW, Env.WalkNoSiteAbove.of_leaf_m9w3 hb hwr hrl hnot hout,
      Env.WalkRealizeOk.of_leaf_m9w3 hb hwr hrl hnot (fun h => by cases h)
        Value.arl_not_sameChildren_m9w3⟩, hlt⟩
  by_cases hland : (∀ a, root.LandSubjectAt (Q₀ ++ Q₁) a → a ∉ (Γ.endLifetimes Alpha).frozen →
        root.LandedAt D Ω₁ (Q₀ ++ Q₁) a) ∧
      ∀ (S X : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
        (τ_p_0' τ_p' : BC.Ty) (w : Value) (a : Lifetime), Q₀ ++ Q₁ = S ++ .deref :: X →
        Read root S (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w) → root.ExposedMB D S →
        w.LandSubjectAt X a → a ∉ (Γ.endLifetimes Alpha).frozen →
        Value.PromiseLanded D Ω₁ root S w τ_p' X a
  · by_cases hfl : BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω₁) α ΑQ = ∅
    swap
    · exact hARL
    have hdr : ∃ out, Env.PostWalkStepW D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ (Ω₁.update i out) ∧
        Write root (Q₀ ++ Q₁) (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) out ∧
        Env.WalkLex (Ω₁.update i out) Ω₁ := by
      obtain ⟨Qf, hQf, hrv₀, hcase⟩ := id hanc
      rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, -, -⟩ | hcase
      · cases b with
        | named x =>
            obtain ⟨m, hm, hrest⟩ := Read.split hrv₀
            obtain rfl := Read.det hm hrK
            obtain ⟨c, hc, hrc₀⟩ := Read.cons_iff.mp hrest
            obtain rfl := Read.det hrc₀ (.base rfl rfl)
            simp only [Value.childAt] at hc
            obtain ⟨hk, hvk⟩ := List.getElem?_eq_some_iff.mp hc
            subst hvk
            have hsiteF : Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root
                (Qf ++ .field k :: Q₁) :=
              ⟨Qf ++ [.field k], Q₁, vs[k], τ, by simp, hanc, .inr hs'⟩
            have houtF : ∀ Q'' Z, Qf ++ .field k :: Q₁ = Q'' ++ Z → Z ≠ [] →
                ¬ Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q'' :=
              fun Q'' Z h => hout Q'' Z (by simpa using h)
            have hrc : Read vs[k] Q₁ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) := hrv
            obtain ⟨f', hwP⟩ := read_write_exists hrc
              (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l)
            obtain ⟨out, hwK⟩ := read_write_exists hrK
              (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
            obtain ⟨hvl, hwfK⟩ :=
              (hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).anchorFacts_m10w3 hb hQf hrK
            by_cases hP : vs[k].LoanSpineAlong false Q₁
            swap
            · exact Env.ProgressOpen.residue_TODO
                (.realizeActDeres hpp hb hanc hs' hout hrl hland)
            obtain ⟨hbad, hspine, hunb⟩ := Env.ProgressOpen.residue_TODO
              (.leafShared hpp hk hb hQf hrK hP hrc hwP hwK hsiteF houtF)
            obtain ⟨hwm, hcl⟩ := Env.ProgressOpen.residue_TODO
              (.realizeActDeresFold hpp hk hb hQf hrK hs' hrc (hfl ▸ hsv) hfv hP hwP hwK)
            have hre := Env.ProgressOpen.actRecheck_m14w3 hpp hk hb hQf hrK hP hrc
              ((hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).deresRecheckH_m14w3 hk hb hQf hrK hP hrc)
              hwP (fun T_d hT hk' hS hdr => hDR ⟨x, Qf, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk,
                T_d, rfl,
                rfl, hQf, hrK, hS, hT, hk', hdr⟩)
            obtain ⟨hsub, hxwf⟩ := (hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).deresSubtype_m11w3
              hk hb hQf hrK hP hrc (hfl ▸ hsv) hwm hcl hfv
            have hwfK' := (hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).foldWfAfter_m12w3 hk hb hQf
              hrK hP hrc hwP hsub hxwf hre
            have hcr := Value.WalkCrossTracked.of_bad_m22w3
              (hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).core.wellFormedAndLive.declsWf hk hwfK' hbad
            obtain ⟨hW, hlt⟩ := Env.PostWalkStepW.of_deres_m9w3 hk hb hQf hrK hvl hwfK hP hrc hwP
              (fun Λ _ => hsub Λ) hwfK' hcr hspine hunb hwK
            refine ⟨out, hW, ?_, hlt⟩
            have hw := Write.append hrK
              (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
            simpa using hw
        | anon =>
            exact Env.ProgressOpen.residue_TODO (.realizeActDeres hpp hb hanc hs' hout hrl hland)
      · exact Env.ProgressOpen.residue_TODO (.realizeActDeres hpp hb hanc hs' hout hrl hland)
    obtain ⟨out, hW, hwr, hlt⟩ := hdr
    have hc := Value.resLoan_flip_childAt_m8w3 (ℓ := ℓ) (α₀ := α₀) (β₀ := β₀) (α := α)
      (α' := none) (β := β) (τ_p := τ_p) (τ_f := τ_f) (v_c := v_c) (vis := vis) (τs_l := τs_l)
    have hne : (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) ≠
        .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l := fun h => by cases h
    exact ⟨_, .inl ⟨hW, Env.WalkNoSiteAbove.of_sameChildren_m8w3 hb hwr hrl hc hout,
      Env.WalkRealizeOk.of_sameChildren_m8w3 hb hwr hrl hc hne hland⟩, hlt⟩
  · exact hARL

/-- **A state of the post-phase walk is done or makes progress** (round m7, w3; the former
    `Env.postWalk_progress_TODO`, its docstring now `Env.ProgressOpen.candidate`'s). The triggers
    T1–T3 give a candidate step (`Env.ProgressOpen.candidate`); when it breaks the walk order
    (`Env.WalkNoSiteAbove`), the outermost pending RightForget or activation site above its
    write is realized first (`Env.progress_of_siteRA_m7w3`). The trigger T4 (a subject still
    below a pending site): a RightForget or activation site of an outer view is realized
    likewise (round m8: T4 is restricted to those sites). The measure is the lex triple
    `Env.WalkLex`. -/
theorem Env.postWalk_progress_m7w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
    (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hnd : ¬ Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω₁ ∨
      Env.WrapArrivalTrigger D Γ (Γ.endLifetimes Alpha) Ω₀ Ω₁ ∨ Env.LandingTrigger Ω₀ Ω₁ ∨
      ¬ Env.NoPendingSubject D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen)
        Ω₁) :
    ∃ Ω₂, Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
  have hT4 : ¬ Env.NoPendingSubject D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live)
      (fun _ => Γ.frozen) Ω₁ → ∃ Ω₂, Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
    intro hnp
    by_cases hra : ∃ (k p : Nat) (b : BC.Binder) (root : Value) (Q : PathElems),
        (Env.outFrames^[k] Ω₁).bindings[p]? = some (b, root) ∧
        Value.PendingSiteRA D Δ Γh root Q
    · obtain ⟨k, p, b, root, Q, hb, hs⟩ := hra
      rw [Env.iterate_outFrames_getElem?] at hb
      rw [hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hs
      exact Env.progress_of_siteRA_m7w3 hpp hb hs
    · exact absurd ⟨fun k π x root _ _ _ _ _ _ _ _ _ hb _ _ _ _ _ ⟨Q, _, _, hs⟩ =>
          absurd ⟨k, π.pos, _, root, Q, hb, hs⟩ hra,
        fun k π x root _ _ hb _ _ ⟨Q, _, _, hs⟩ => absurd ⟨k, π.pos, _, root, Q, hb, hs⟩ hra⟩ hnp
  have hT13 : ¬ Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω₁ ∨
      Env.WrapArrivalTrigger D Γ (Γ.endLifetimes Alpha) Ω₀ Ω₁ ∨ Env.LandingTrigger Ω₀ Ω₁ →
      ∃ Ω₂, Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ ∧ Env.WalkLex Ω₂ Ω₁ := by
    intro h13
    by_cases hra : ∃ (i : Nat) (b : BC.Binder) (root : Value) (Q : PathElems),
        Ω₁.bindings[i]? = some (b, root) ∧
        Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q
    · obtain ⟨i, b, root, Q, hget, hs⟩ := hra
      exact Env.progress_of_siteRA_m7w3 hpp hget hs
    · have hnoRA : ∀ (i : Nat) (b : BC.Binder) (root : Value) (Q : PathElems),
          Ω₁.bindings[i]? = some (b, root) →
          ¬ Value.PendingSiteRA D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) root Q :=
        fun i b root Q hb hs => hra ⟨i, b, root, Q, hb, hs⟩
      obtain ⟨Ω₂, ⟨hW, hRO⟩, hlt⟩ := Env.ProgressOpen.residue_TODO (.candidate hpp h13 hnoRA)
      exact ⟨Ω₂, .inl ⟨hW, fun i b root _ _ _ _ hb _ _ _ _ Q _ _ _ => hnoRA i b root Q hb,
        hRO⟩, hlt⟩
  rcases hnd with h | h | h | h
  · exact hT13 (.inl h)
  · exact hT13 (.inr (.inl h))
  · exact hT13 (.inr (.inr h))
  · exact hT4 h

/-- **The post-phase walk exists** (`Env.walk_of_progressLex3_m7w3` on `Env.WalkLex`'s triple
    `(Env.openMbCount, Env.rlFreeCount, Env.walkNodes)`, F6″ §9.3.5 and round m7: a `leafRes`
    lowers the second, a wrapping leaf over no open borrow the third; each state not done making
    progress by `Env.postWalk_progress_m7w3`): at its end `Env.WrapDone` holds, no
    arrival or landing trigger remains, and (round 59, K11″ D8) no subject of `Env.P3DNext` is
    still below a pending site (`Env.NoPendingSubject`). -/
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
    (hP3 : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.P3DNext D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen) Ω₁)
    (hΓh : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Γh = Env.hctx (Γ.endLifetimes Alpha) Ω₁)
    (hcoreW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁) :
    ∃ Ω_w, Relation.ReflTransGen
        (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k))
        Ω.dropDeadHidden Ω_w ∧
      Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω_w ∧
      Env.WrapDoneArrivals D Γ (Γ.endLifetimes Alpha) Ω₀ Ω_w ∧ ¬ Env.LandingTrigger Ω₀ Ω_w ∧
      Env.NoPendingSubject D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen)
        Ω_w := by
  obtain ⟨Ω_w, hw, hd, hna, hnl, hnp⟩ := Env.walk_of_progressLex3_m7w3
    (I := fun Ω₁ => Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁)
    (Done := fun Ω₁ => Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
      ¬ Env.WrapArrivalTrigger D Γ (Γ.endLifetimes Alpha) Ω₀ Ω₁ ∧ ¬ Env.LandingTrigger Ω₀ Ω₁ ∧
      Env.NoPendingSubject D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen)
        Ω₁)
    (fun Ω₁ => (Ω₁.openMbCount, Ω₁.rlFreeCount, Ω₁.walkNodes)) (fun Ω₁ hreach => by
      by_cases hdone : Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
          ¬ Env.WrapArrivalTrigger D Γ (Γ.endLifetimes Alpha) Ω₀ Ω₁ ∧
          ¬ Env.LandingTrigger Ω₀ Ω₁ ∧
          Env.NoPendingSubject D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live)
            (fun _ => Γ.frozen) Ω₁
      · exact .inl hdone
      · refine .inr ?_
        have hnd : ¬ Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω₁ ∨
            Env.WrapArrivalTrigger D Γ (Γ.endLifetimes Alpha) Ω₀ Ω₁ ∨
            Env.LandingTrigger Ω₀ Ω₁ ∨
            ¬ Env.NoPendingSubject D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live)
              (fun _ => Γ.frozen) Ω₁ := by
          by_cases h₁ : Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω₁
          · by_cases h₂ : Env.WrapArrivalTrigger D Γ (Γ.endLifetimes Alpha) Ω₀ Ω₁
            · exact .inr (.inl h₂)
            · by_cases h₃ : Env.LandingTrigger Ω₀ Ω₁
              · exact .inr (.inr (.inl h₃))
              · exact .inr (.inr (.inr fun h₄ => hdone ⟨h₁, h₂, h₃, h₄⟩))
          · exact .inl h₁
        obtain ⟨Ω₂, hs, hlt⟩ := Env.postWalk_progress_m7w3 (Φ := Φ)
          ⟨hinv, ⟨_, _, _, hbatch, hsteps, hinvf, hend⟩, hw, hd, hc, hacyc, hhw, hf, hp, hpl, horc,
            hac, hvf, hreach, hgroup, hll₀, hP3 Ω₁ hreach, hΓh Ω₁ hreach, hcoreW Ω₁ hreach⟩
            hnd
        exact ⟨Ω₂, hs, hreach.tail hs, hlt⟩)
    Ω.dropDeadHidden .refl
  exact ⟨Ω_w, hw, hd, Env.WrapDoneArrivals.of_not_trigger hna, hnl, hnp⟩

/-- A property of environments kept by every step of the post-phase walk (`Env.PostWalkStep`,
    any tracked family): `Env.postPhaseWalk_kit` carries it from the closing drop to the end of the
    walk. -/
def Env.WalkStable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (K : Env → Prop) : Prop :=
  ∀ (Tr : Nat → Lifetime → Prop) (Ω Ω' : Env), Env.PostWalkStep D Δ Γ Tr Ω Ω' → K Ω → K Ω'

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
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ ih =>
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
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ ih => exact (hset hk hrK₁ hwR ih).cons _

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
  | step hk _ _ _ _ _ hrK₁ hin hwR _ _ ih =>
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
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ ih =>
      intro hK
      have hf := hK.read (Read.adtField_pwc hk)
      exact Value.PhiFoldExistsV.raiseField hk hK (hf.write hwR (ih (hf.read hrK₁)))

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

/-- **The rest of the End-exit kit is kept by the walk** (`Env.WalkStable`): the anchor's raise
    keeps the folds (`Value.RaiseWrap.folds_perm`, so `Γ^Ω`), the pinned contents' dead anchors
    (`Value.RaiseWrap.pmbAnchorsHidden`, `Value.RaiseWrap.anchorsDead` for a write below a pinned
    borrow) and `phi_fold_exists` (`Value.RaiseWrap.phiFoldExists`). Round 41: every kind at once,
    replacing the chain residue. -/
theorem Env.ExitKitRest.walkStable (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env.WalkStable D Δ Γ (Env.ExitKitRest D Δ Γ) := by
  intro Tr Ω Ω' hs hk
  rcases hs with ⟨hs, -, -⟩ | ⟨⟨i, hfd, -⟩, -⟩
  swap
  · exact hfd.kitRest_m16w3 hk
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK,
    hrw, -, -, -, -, hwK, rfl⟩ := hs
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
    hidden lifetimes and anchor pairs, the variable payloads and pin premises kept, no arrival or
    landing trigger left, and every property kept by the walk's steps (`Env.WalkStable`) carried. -/
theorem Env.postPhaseWalk_kit {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env}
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
    {Γh : BC.LftCtx}
    (hP3 : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.P3DNext D Δ Γh (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen) Ω₁)
    (hΓh : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Γh = Env.hctx (Γ.endLifetimes Alpha) Ω₁)
    {S : Set Nat}
    (hsrc : Env.SourceAt D Δ (Env.hctx Γ Ω₀) (Env.hctx Γ Ω₀) (Alpha.filter (· ∉ Ω₀.hidden)) S
      Ω_b)
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω₀.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω₀) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀) :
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
      Env.WrapDoneArrivals D Γ (Γ.endLifetimes Alpha) Ω₀ Ω_w ∧ ¬ Env.LandingTrigger Ω₀ Ω_w ∧
      Env.P3DK D (fun _ => (Γ.endLifetimes Alpha).live) (fun _ => Γ.frozen) Ω_w ∧
      ∀ K : Env → Prop, Env.WalkStable D Δ (Γ.endLifetimes Alpha) K → K Ω.dropDeadHidden →
        K Ω_w := by
  have haa : Env.AnchorsAcyclic Ω :=
    (hinvf.anchorsAcyclic.mono fun _ hp => (hend.mem_anchors.mp hp).1).real
  have hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden :=
    Env.FrozenKillStepsPreWrap.reorgEnd_exit hinv hbatch hsteps hinvf hend hsrc hS hSE
  obtain ⟨hdropStep, hstart, htoStart⟩ :=
    Env.dropDeadHidden_simPreWrap hw.declsWf hw hd hc hacyc hhw hf hp hpl hfks horc hac hvf haa
  have hcoreW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁ := fun _ hr =>
    (Env.postWalk_carry hr hstart.toCore hstart.frozenKillStepsPre.preWrap).2.1
  obtain ⟨Ω_w, hwalk, hdone, harr, hnl, hnp⟩ := Env.postPhaseWalk_walk hinv hbatch hsteps hinvf
    hend hw hd hc hacyc hhw hf hp hpl horc hac hvf hgroup hll₀ hP3 hΓh hcoreW
  obtain ⟨hr, hcore, hfks', hto, hh, ha, hv, hpin, hF⟩ :=
    Env.postWalk_carry hwalk hstart.toCore hstart.frozenKillStepsPre.preWrap
  refine ⟨Ω_w, hdropStep.trans hr, hcore.toPending_wrapDone hfks' hdone, hto.trans htoStart,
    fun Γ₀ hv₀ => hv Γ₀ (Env.VarPayloadsFrozen.dropDeadHidden hv₀), hpin, hF,
    hh, ?_, harr, hnl, (hP3 Ω_w hwalk).done_m8w3 hnp (Env.ProgressOpen.residue_TODO
      (.deadSiteLanded (Φ := Φ) ⟨hinv, ⟨_, _, _, hbatch, hsteps, hinvf, hend⟩, hw, hd, hc, hacyc,
        hhw, hf, hp, hpl, horc, hac, hvf, hwalk, hgroup, hll₀, hP3 Ω_w hwalk, hΓh Ω_w hwalk,
        hcoreW Ω_w hwalk⟩ hdone
        harr hnl hnp)),
    fun K hKs hk => ?_⟩
  · rw [ha]
  · clear hr hcore hfks' hto hh ha hv hpin hF hdone harr hnl hnp
    induction hwalk with
    | refl => exact hk
    | tail _ hlast ih => exact hKs _ _ _ hlast ih

end BorrowCheck.LLBCA

end

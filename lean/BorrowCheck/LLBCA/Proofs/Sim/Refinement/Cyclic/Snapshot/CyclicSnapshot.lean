module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsOrdinary
public import BorrowCheck.LLBCA.Proofs.Typing.BorrowCurrent
public import BorrowCheck.BC.Proofs.SnapErase

@[expose] public section

namespace BorrowCheck.LLBCA

theorem latestFuture_repeat_eq (τ : BC.Value) (n : Nat) :
    latestFuture τ (List.replicate n τ) = τ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- A latest view through a replicated suffix: the base when the suffix is empty,
    the replicated view otherwise. -/
theorem latestFuture_replicate_le {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {b τ_f r : BC.Value} {τs : List BC.Value}
    (h₀ : BC.Subtype D Δ Γ ∅ b τ_f) (h₁ : BC.Subtype D Δ Γ ∅ r (latestFuture τ_f τs)) :
    BC.Subtype D Δ Γ ∅ (latestFuture b (List.replicate τs.length r))
      (latestFuture τ_f τs) := by
  cases τs with
  | nil => simpa only [List.length_nil, List.replicate_zero, latestFuture] using h₀
  | cons τ τs =>
      simpa only [List.length_cons, List.replicate_succ, latestFuture,
        latestFuture_repeat_eq] using h₁

/-- Proof-only data of one snapshot pass. `base ℓ` is the source payload image of
    the cyclic mutable borrow `ℓ`; `lview ℓ` is the rollback view replicated in the
    suffix of the cyclic mutable loan `ℓ`; `bview ℓ` is the rollback view replicated
    in the suffix of the (cyclic) reserved borrow `ℓ` in hidden mode. The views are
    erasures (`BC.SnapErasure`) of the base, resp. promise, at the sequence's own
    index that lie below its latest future at `∅` (`Value.SnapshotBounds`). -/
structure SnapTable where
  base : LoanId → BC.Value
  bview : LoanId → BC.Value
  lview : LoanId → BC.Value

instance : CoeFun SnapTable (fun _ => LoanId → BC.Value) := ⟨SnapTable.base⟩

mutual
/-- A finite physical pass, not an operational step by itself. The table is
    intended to contain source retained-payload images. Only cyclic payloads
    enable constructor exposure, synchronization of current shared views, and
    materialization of activated annotations and of the rollback views of
    cyclic-loan and reserved-borrow suffixes. -/
def Value.cyclicSnapshot (bases : SnapTable) (hidden : Bool) : Value → Value
  | .lit q lv => .lit q lv
  | .ifThenElse s b v τ => .ifThenElse s b (v.cyclicSnapshot bases hidden) τ
  | .var x v => .var x (v.cyclicSnapshot bases hidden)
  | .tuple vs => .tuple (Values.cyclicSnapshot bases hidden vs)
  | .box v => .box (v.cyclicSnapshot bases hidden)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p v => .mutBorrow ℓ α₀ α τ_p (v.cyclicSnapshot bases hidden)
  | .deadMutBorrow α τ_p τ_c v =>
      .deadMutBorrow α τ_p τ_c (Value.cyclicSnapshotOpt bases hidden v)
  | .cyclicMutBorrow ℓ Α_c α τ_p τ_c v =>
      .cyclicMutBorrow ℓ Α_c α τ_p τ_c (v.cyclicSnapshot bases true)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (v.cyclicSnapshot bases hidden) τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α (v.cyclicSnapshot bases hidden)
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α (v.cyclicSnapshot bases hidden)
  | .shrBorrow ℓ α₀ τ₀ α τ => .shrBorrow ℓ α₀ τ₀ α (if hidden then τ₀ else τ)
  | .deadShrBorrow α τ v => .deadShrBorrow α τ (Value.cyclicSnapshotOpt bases hidden v)
  | .bot v τ => .bot (Value.cyclicSnapshotOpt bases hidden v) τ
  | .adt T n cons αs τs vs =>
      .adt T n (cons || hidden) (if !cons && hidden then none else αs) τs
        (Values.cyclicSnapshot bases hidden vs)
  | .cyclicMutLoan vis ℓ Α_c α _ τs =>
      .cyclicMutLoan vis ℓ Α_c α (bases ℓ) (List.replicate τs.length (bases.lview ℓ))
  | .resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      .resLoan res ℓ α₀ α p (c.cyclicSnapshot bases hidden) vis β₀ β f ts
  | .resBorrow res_b ℓ α₀ α p ts β₀ β f =>
      .resBorrow res_b ℓ α₀ α p
        (if hidden then List.replicate ts.length (bases.bview ℓ) else ts) β₀ β f
  | .activatedResLoan α p c β f v =>
      let w := v.cyclicSnapshot bases hidden
      .activatedResLoan α p c β (if hidden && β.isNone then w.toBC else f) w
  | .activatedResBorrow α p β f v =>
      let w := v.cyclicSnapshot bases hidden
      .activatedResBorrow α
        (if hidden && β.isSome then w.toBC.borrowCurrent.getD p else p)
        β f w
  | .cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      .cyclicResLoan vis ℓ Α_c β₀ β f ts (c.cyclicSnapshot bases true)
  | .cyclicResBorrow ℓ Α_c β₀ β f p ts =>
      .cyclicResBorrow ℓ Α_c β₀ β f p
        (if hidden then List.replicate ts.length (bases.bview ℓ) else ts)
termination_by v => sizeOf v

def Values.cyclicSnapshot (bases : SnapTable) (hidden : Bool) :
    List Value → List Value
  | [] => []
  | v :: vs => v.cyclicSnapshot bases hidden :: Values.cyclicSnapshot bases hidden vs
termination_by vs => sizeOf vs

def Value.cyclicSnapshotOpt (bases : SnapTable) (hidden : Bool) :
    Option Value → Option Value
  | none => none
  | some v => some (v.cyclicSnapshot bases hidden)
termination_by v => sizeOf v
end

/-- Source-derived cyclic-base bounds, rollback views and readiness of live
    activated borrows, for a value well formed at `Α`. The views are erasures at
    the index `Value.alphaAt` assigns to their sequence. No target typing, target
    invariant, or assumed refinement step occurs here. -/
structure Value.SnapshotBounds (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Α : BC.LftSet) (bases : SnapTable) (v : Value) : Prop where
  cml : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    (bases ℓ).WellFormed D Δ.toBC ∧ BC.Subtype D Δ.toBC Γ ∅ (bases ℓ) τ_f
  cmlView : ∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
    Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    BC.SnapErasure D Γ (Value.alphaAt Γ Α v P) (bases ℓ) (bases.lview ℓ) ∧
      BC.Subtype D Δ.toBC Γ ∅ (bases.lview ℓ) (latestFuture τ_f τs)
  rb : ∀ {P : PathElems} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Value}
    {ts : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime} {f : BC.Value},
    Read v P (.resBorrow res ℓ α₀ α p ts β₀ β f) →
    BC.SnapErasure D Γ (BC.LftSet.filterLe Γ (some β₀) (Value.alphaAt Γ Α v P)) p
        (bases.bview ℓ) ∧
      BC.Subtype D Δ.toBC Γ ∅ (bases.bview ℓ) (latestFuture p ts)
  crb : ∀ {P : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {f p : BC.Value} {ts : List BC.Value},
    Read v P (.cyclicResBorrow ℓ Α_c β₀ β f p ts) →
    BC.SnapErasure D Γ (BC.LftSet.filterLe Γ (some β₀) (Value.alphaAt Γ Α v P)) p
        (bases.bview ℓ) ∧
      BC.Subtype D Δ.toBC Γ ∅ (bases.bview ℓ) (latestFuture p ts)
  ready : ∀ {P : PathElems} {α : Option Lifetime} {β : Lifetime}
    {p f : BC.Value} {c : Value},
    Read v P (.activatedResBorrow α p (some β) f c) → BC.LftLive Γ β

instance : CoeFun (Value.SnapshotBounds D Δ Γ Α bases v)
    (fun _ => ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      (bases ℓ).WellFormed D Δ.toBC ∧ BC.Subtype D Δ.toBC Γ ∅ (bases ℓ) τ_f) :=
  ⟨Value.SnapshotBounds.cml⟩

theorem Value.SnapshotBounds.subread
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {bases : SnapTable} {v c : Value} {P : PathElems}
    (h : v.SnapshotBounds D Δ Γ Α bases) (hr : Read v P c) :
    c.SnapshotBounds D Δ Γ (Value.alphaAt Γ Α v P) bases where
  cml Q vis ℓ Α_c α τ_f τs hc := h _ _ _ _ _ _ _ (hr.append hc)
  cmlView hc := by
    have hv := h.cmlView (hr.append hc)
    rwa [Value.alphaAt_append hr] at hv
  rb hc := by
    have hv := h.rb (hr.append hc)
    rwa [Value.alphaAt_append hr] at hv
  crb hc := by
    have hv := h.crb (hr.append hc)
    rwa [Value.alphaAt_append hr] at hv
  ready hc := h.ready (hr.append hc)

theorem Value.alphaAt_fieldTuple {Γ : BC.LftCtx} {Α : BC.LftSet} {vs : List Value}
    {i : Nat} (hi : i < vs.length) :
    Value.alphaAt Γ Α (.tuple vs) [.field i] = Α := by
  simp only [Value.alphaAt, List.getElem?_eq_getElem hi]

theorem Value.alphaAt_fieldAdt {Γ : BC.LftCtx} {Α : BC.LftSet} {T : String} {n : Nat}
    {cons : Bool} {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {i : Nat} (hi : i < vs.length) :
    Value.alphaAt Γ Α (.adt T n cons αs τs vs) [.field i] = Α := by
  simp only [Value.alphaAt, List.getElem?_eq_getElem hi]

/-- `Value.SnapshotBounds.subread` at a named index. -/
theorem Value.SnapshotBounds.subread_at
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet}
    {bases : SnapTable} {v c : Value} {P : PathElems}
    (h : v.SnapshotBounds D Δ Γ Α bases) (hr : Read v P c)
    (heq : Value.alphaAt Γ Α v P = Α') :
    c.SnapshotBounds D Δ Γ Α' bases :=
  heq ▸ h.subread hr

theorem Values.cyclicSnapshot_length (bases : SnapTable) (hidden : Bool)
    (vs : List Value) :
    (Values.cyclicSnapshot bases hidden vs).length = vs.length := by
  induction vs with
  | nil => simp only [Values.cyclicSnapshot]
  | cons v vs ih => simpa only [Values.cyclicSnapshot, List.length_cons] using congrArg Nat.succ ih

theorem Values.cyclicSnapshot_get
    (bases : SnapTable) (hidden : Bool)
    (vs : List Value) (i : Nat) (hi : i < vs.length) :
    (Values.cyclicSnapshot bases hidden vs)[i]'(by
      simpa only [Values.cyclicSnapshot_length] using hi) =
      vs[i].cyclicSnapshot bases hidden := by
  induction vs generalizing i with
  | nil => cases hi
  | cons v vs ih =>
      cases i with
      | zero => simp only [Values.cyclicSnapshot, List.getElem_cons_zero]
      | succ i =>
          simpa only [Values.cyclicSnapshot, List.getElem_cons_succ] using
            ih i (Nat.lt_of_succ_lt_succ hi)

theorem Values.cyclicSnapshot_lookup
    {bases : SnapTable} {hidden : Bool}
    {vs : List Value} {i : Nat} {v : Value}
    (h : vs[i]? = some v) :
    (Values.cyclicSnapshot bases hidden vs)[i]? = some (v.cyclicSnapshot bases hidden) := by
  obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp h
  have hi' : i < (Values.cyclicSnapshot bases hidden vs).length := by
    simpa only [Values.cyclicSnapshot_length] using hi
  rw [List.getElem?_eq_getElem hi', Values.cyclicSnapshot_get bases hidden vs i hi, heq]

/-- Physical reads survive the pass. Entering a retained cyclic payload may
    enable the hidden mode; the path and its actual endpoint are unchanged. -/
theorem Read.cyclicSnapshot
    {v r : Value} {P : PathElems} (h : Read v P r)
    (bases : SnapTable) (hidden : Bool) :
    ∃ hidden', Read (v.cyclicSnapshot bases hidden) P (r.cyclicSnapshot bases hidden') := by
  induction h generalizing hidden with
  | ifThenElse hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .ifThenElse (by rw [hv, Value.cyclicSnapshot]) hP hs⟩
  | resLoan hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .resLoan (by rw [hv, Value.cyclicSnapshot]) hP hs⟩
  | activatedResLoan hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .activatedResLoan (by rw [hv, Value.cyclicSnapshot]) hP hs⟩
  | activatedResBorrow hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .activatedResBorrow (by rw [hv, Value.cyclicSnapshot]) hP hs⟩
  | cyclicResLoan hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih true
      exact ⟨hidden', .cyclicResLoan (by rw [hv, Value.cyclicSnapshot]) hP hs⟩
  | base hP hr =>
      subst_vars
      exact ⟨hidden, .base rfl rfl⟩
  | var hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .var (by rw [hv, Value.cyclicSnapshot]) hP hs⟩
  | derefBox hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .derefBox (by rw [hv, Value.cyclicSnapshot]) hP hs⟩
  | derefMutBorrow hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .derefMutBorrow (by rw [hv, Value.cyclicSnapshot]) hP hs⟩
  | deadMutBorrow hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .deadMutBorrow
        (by rw [hv, Value.cyclicSnapshot, Value.cyclicSnapshotOpt]) hP hs⟩
  | deadShrBorrow hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .deadShrBorrow
        (by rw [hv, Value.cyclicSnapshot, Value.cyclicSnapshotOpt]) hP hs⟩
  | cyclicMutBorrow hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih true
      exact ⟨hidden', .cyclicMutBorrow (by rw [hv, Value.cyclicSnapshot]) hP hs⟩
  | virtualMutLoan hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .virtualMutLoan (by rw [hv, Value.cyclicSnapshot]) hP hs⟩
  | fakeMutLoan hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .fakeMutLoan (by rw [hv, Value.cyclicSnapshot]) hP hs⟩
  | bot hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .bot
        (by rw [hv, Value.cyclicSnapshot, Value.cyclicSnapshotOpt]) hP hs⟩
  | shrLoan hv hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .shrLoan (by rw [hv, Value.cyclicSnapshot]) hP hs⟩
  | fieldTuple hv hget hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .fieldTuple (by rw [hv, Value.cyclicSnapshot])
        (Values.cyclicSnapshot_lookup hget) hP hs⟩
  | fieldAdt hv hget hP hr ih =>
      obtain ⟨hidden', hs⟩ := ih hidden
      exact ⟨hidden', .fieldAdt (by rw [hv, Value.cyclicSnapshot])
        (Values.cyclicSnapshot_lookup hget) hP hs⟩

theorem Value.cyclicSnapshot_ordinaryBases
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {bases : SnapTable} {v : Value}
    (hidden : Bool) (hb : v.SnapshotBounds D Δ Γ Α bases) :
    CyclicRepr.OrdinaryBases D Δ Γ v (v.cyclicSnapshot bases hidden) where
  cml hr := by
    obtain ⟨hidden', hout⟩ := hr.cyclicSnapshot bases hidden
    rw [Value.cyclicSnapshot] at hout
    exact ⟨_, _, hout, latestFuture_replicate_le (hb _ _ _ _ _ _ _ hr).2 (hb.cmlView hr).2⟩
  rb hr := by
    obtain ⟨hidden', hout⟩ := hr.cyclicSnapshot bases hidden
    rw [Value.cyclicSnapshot] at hout
    cases hidden' with
    | false => exact ⟨_, hout, .refl rfl⟩
    | true => exact ⟨_, hout, latestFuture_replicate_le (.refl rfl) (hb.rb hr).2⟩
  crb hr := by
    obtain ⟨hidden', hout⟩ := hr.cyclicSnapshot bases hidden
    rw [Value.cyclicSnapshot] at hout
    cases hidden' with
    | false => exact ⟨_, _, hout, .refl rfl⟩
    | true => exact ⟨_, _, hout, latestFuture_replicate_le (.refl rfl) (hb.crb hr).2⟩

/-- Recover representation from source bounds and the constructed local
    target WF. Whole-binding checks and same-target cyclic pairs remain separate. -/
theorem Value.cyclicSnapshot_repr_of_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool}
    {bases : SnapTable} (v : Value) (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ Γ Α allow)
    (hw : (v.cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ Α bases) :
    CyclicRepr D Δ Γ v (v.cyclicSnapshot bases hidden) := by
  rw [Value.cyclicSnapshot.eq_def] at hw ⊢
  cases v with
  | ifThenElse s b c τ =>
      exact ⟨rfl, rfl, rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.1 hw.1
        (hb.subread (.ifThenElse rfl rfl (.base rfl rfl)))⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      exact ⟨rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.2.1 hw.2.2.2.1
        (hb.subread (Read.resLoan rfl rfl (.base rfl rfl)))⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f =>
      cases hidden with
      | false =>
          refine ⟨rfl, ?_⟩
          clear hv hw hb
          induction ts with
          | nil => exact .nil
          | cons τ ts ih => exact .cons (.refl rfl) ih
      | true =>
          refine ⟨rfl, ?_⟩
          have hview := ((hb.rb (.base rfl rfl)).1.shared (Δ := Δ.toBC)) Γ
          have hbelow : ∀ τ ∈ ts, BC.SharedSubtype D Δ.toBC Γ (bases.bview ℓ) τ :=
            fun τ hτ => .transRule hview
              ((hv.2.2.2.2.1.mem_subtype (.tail _ hτ)).toShared hD hv.2.2.2.2.2.2.1)
          clear hv hw hb hview
          induction ts with
          | nil => exact .nil
          | cons τ ts ih =>
              exact .cons (hbelow τ (by simp))
                (ih (fun σ hσ => hbelow σ (by simp [hσ])))
  | activatedResLoan α p c β f v =>
      have hchild := v.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.1 hw.2.2.1
        (hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl)))
      refine ⟨rfl, ?_, hchild⟩
      cases hidden with
      | false => exact .inl rfl
      | true =>
          cases β with
          | none => exact .inr ⟨rfl, rfl⟩
          | some β => exact .inl rfl
  | activatedResBorrow α p β f v =>
      have hbc := hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl))
      have hchild := v.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.1 hw.2.1 hbc
      have hdec := hchild.toBC_subtype (v.cyclicSnapshot_ordinaryBases hidden hbc) hv.2.1 hw.2.1
      refine ⟨rfl, ?_, hchild⟩
      cases hidden with
      | false => exact .refl rfl
      | true =>
          cases β with
          | none => exact .refl rfl
          | some β =>
              cases hc : (v.cyclicSnapshot bases true).toBC.borrowCurrent with
              | none =>
                  simp only [Option.getD_none, Bool.true_and, Option.isSome_some, ↓reduceIte]
                  exact .refl rfl
              | some c =>
                  /- TODO(proof): the activated borrow's `HasType … Α v (MB β f p)` only
                     yields `current ≤ p` at `filterLe Γ β Α` (BC Subtype-MutableBorrow),
                     while `CyclicRepr` (activatedResBorrow clause) demands `≤ p` at `∅` for
                     the synchronized promise. Relaxing the `CyclicRepr` index does not help:
                     its consumers `toBC_subtype_empty` and
                     `cyclicSnapshot_frozen_forgettable` need the decrease at `∅`. The repair
                     is for the snapshot to hide the visible shared loans of the current
                     that only `filterLe Γ β Α` justifies (feas-snap-hiding.md, problem C),
                     which is legal now that `cyclicSetJustified` is gone (the hiding
                     lemmas are in `Typing/HideSubsumed.lean`).
                     Example of a state that needs the hiding: Γ with live γ, β, γ' and
                     `γ ≤ β`, `γ ≤ γ'`; Α = {γ'};
                     v = `MB ℓ (some β) (some β) u32 (SL true ℓ₂ γ 0u32)`, p = f = u32: the
                     unchanged snapshot gives c = `SL γ u32`, and `SL γ u32 ≤ u32` at `∅`
                     is underivable while γ is live.
                     Hiding is not sufficient: with the same Γ and Α, take
                     v = `MB ℓ (some β) (some β) f (ML true ℓ₂ δ δ (SL γ u32) [])` (live δ,
                     its borrow elsewhere) and p = `ML δ u32`. Then
                     `ML δ (SL γ u32) ≤ ML δ u32` at `filterLe Γ β Α` (Subtype-MutableLoan,
                     then Subtype-SharedLoan-Subsumed), but `SL γ u32` is the future
                     annotation of `ℓ₂`, which no hiding reaches, and the synchronized
                     promise `ML δ (SL γ u32) ≤ ML δ u32` fails at `∅`. A fix must choose an
                     erased promise instead (`SnapErasure` at `filterLe Γ β Α`, via
                     `BC.Subtype.guidedErasure_self`, which also suits the shared
                     reflection), which needs the local index, i.e. a table keyed by a
                     unique id of the borrow under the activated borrow or an
                     index-aware snapshot. -/
                  sorry
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      exact ⟨rfl, c.cyclicSnapshot_repr_of_wellFormed true hD hv.2.2.2.1 hw.2.2.2.1
        (hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl)))⟩
  | cyclicResBorrow ℓ Α_c β₀ β f p ts =>
      cases hidden with
      | false =>
          refine ⟨rfl, .refl rfl, ?_⟩
          clear hv hw hb
          induction ts with
          | nil => exact .nil
          | cons τ ts ih => exact .cons (.refl rfl) ih
      | true =>
          refine ⟨rfl, .refl rfl, ?_⟩
          have hview := ((hb.crb (.base rfl rfl)).1.shared (Δ := Δ.toBC)) Γ
          have hbelow : ∀ τ ∈ ts, BC.SharedSubtype D Δ.toBC Γ (bases.bview ℓ) τ :=
            fun τ hτ => .transRule hview
              ((hv.2.2.2.1.mem_subtype (.tail _ hτ)).toShared hD hv.2.2.2.2.2.1)
          clear hv hw hb hview
          induction ts with
          | nil => exact .nil
          | cons τ ts ih =>
              exact .cons (hbelow τ (by simp))
                (ih (fun σ hσ => hbelow σ (by simp [hσ])))
  | lit q lv => exact ⟨rfl, rfl⟩
  | var x c =>
      obtain ⟨τ, hτ, hc, hrest⟩ := hv
      obtain ⟨τ', hτ', hc', hrest'⟩ := hw
      exact ⟨rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hc hc'
        (hb.subread (Read.var rfl rfl (.base rfl rfl)))⟩
  | mutLoan vis ℓ α₀ α τ_f τs => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      cases hidden with
      | false => exact ⟨rfl, rfl, rfl, rfl, .refl rfl⟩
      | true => exact ⟨rfl, rfl, rfl, rfl, hv.2.1⟩
  | box c =>
      exact c.cyclicSnapshot_repr_of_wellFormed hidden hD hv hw
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
  | mutBorrow ℓ α₀ α τ c =>
      exact ⟨rfl, rfl, rfl, rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.1 hw.2.2.1
        (hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl)))⟩
  | cyclicMutBorrow ℓ Α_c α τ_p τ_c c =>
      exact ⟨rfl, rfl, rfl, rfl, rfl, c.cyclicSnapshot_repr_of_wellFormed true hD hv.2.2.2.1
        hw.2.2.2.1
        (hb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)))⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      exact ⟨rfl, rfl, rfl, rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.1 hw.1
        (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl)))⟩
  | fakeMutLoan α c =>
      exact ⟨rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hv hw
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)))⟩
  | shrLoan vis ℓ α c =>
      exact ⟨rfl, rfl, rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2 hw.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl)))⟩
  | deadMutBorrow α τ_p τ_c c =>
      dsimp only at hw ⊢
      rw [Value.cyclicSnapshotOpt.eq_def] at hw ⊢
      cases c with
      | none => exact ⟨rfl, rfl, rfl, trivial⟩
      | some c =>
          exact ⟨rfl, rfl, rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.2.2.1 hw.2.2.2.2.1
            (hb.subread (Read.deadMutBorrow rfl rfl (.base rfl rfl)))⟩
  | deadShrBorrow α τ c =>
      dsimp only at hw ⊢
      rw [Value.cyclicSnapshotOpt.eq_def] at hw ⊢
      cases c with
      | none => exact ⟨rfl, rfl, trivial⟩
      | some c =>
          exact ⟨rfl, rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.2.1 hw.2.2.2.1
            (hb.subread (Read.deadShrBorrow rfl rfl (.base rfl rfl)))⟩
  | bot c τ =>
      dsimp only at hw ⊢
      rw [Value.cyclicSnapshotOpt.eq_def] at hw ⊢
      cases c with
      | none => exact ⟨rfl, trivial⟩
      | some c =>
          exact ⟨rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.1 hw.2.2.1
            (hb.subread (Read.bot rfl rfl (.base rfl rfl)))⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨hwBase, hbase⟩ := hb [] vis ℓ Α_c α τ_f τs (.base rfl rfl)
      have hs := hbase.toShared hD hwBase
      have hview := ((hb.cmlView (.base rfl rfl)).1.shared (Δ := Δ.toBC)) Γ
      have hbelow : ∀ τ ∈ τs, BC.SharedSubtype D Δ.toBC Γ (bases.lview ℓ) τ :=
        fun τ hτ => .transRule hview (.transRule hs
          ((hv.2.2.1.mem_subtype (.tail _ hτ)).toShared hD hv.2.2.2.1))
      refine ⟨rfl, rfl, rfl, rfl, hs, ?_⟩
      clear hv hw hb hview hs
      induction τs with
      | nil => exact .nil
      | cons τ τs ih =>
          exact .cons (hbelow τ (by simp))
            (ih (fun σ hσ => hbelow σ (by simp [hσ])))
  | tuple cs =>
      have hall : ∀ i (hi : i < cs.length),
          CyclicRepr D Δ Γ cs[i] (cs[i].cyclicSnapshot bases hidden) := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        have hi' : i < (Values.cyclicSnapshot bases hidden cs).length := by
          simpa only [Values.cyclicSnapshot_length] using hi
        have hwi := Values.WellFormed.get hw i hi'
        rw [Values.cyclicSnapshot_get bases hidden cs i hi] at hwi
        exact cs[i].cyclicSnapshot_repr_of_wellFormed hidden hD (Values.WellFormed.get hv i hi) hwi
          (hb.subread_at
            (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
            (Value.alphaAt_fieldTuple hi))
      change CyclicReprList D Δ Γ cs (Values.cyclicSnapshot bases hidden cs)
      clear hv hw hb
      induction cs with
      | nil => simp only [Values.cyclicSnapshot, CyclicReprList]
      | cons c cs ih =>
          rw [Values.cyclicSnapshot]
          exact ⟨hall 0 (by simp), ih (fun i hi => hall (i + 1) (by simpa using hi))⟩
  | adt T n cons αs τs cs =>
      have hall : ∀ i (hi : i < cs.length),
          CyclicRepr D Δ Γ cs[i] (cs[i].cyclicSnapshot bases hidden) := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        have hi' : i < (Values.cyclicSnapshot bases hidden cs).length := by
          simpa only [Values.cyclicSnapshot_length] using hi
        have hwi := Values.WellFormed.get hw.2.1 i hi'
        rw [Values.cyclicSnapshot_get bases hidden cs i hi] at hwi
        exact cs[i].cyclicSnapshot_repr_of_wellFormed hidden hD (Values.WellFormed.get hv.2.1 i hi) hwi
          (hb.subread_at
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
            (Value.alphaAt_fieldAdt hi))
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · cases hidden with
        | false => exact Or.inl ⟨by simp, by simp⟩
        | true =>
            cases cons with
            | false => exact Or.inr ⟨rfl, rfl, rfl⟩
            | true => exact Or.inl ⟨rfl, rfl⟩
      · clear hv hw hb
        induction cs with
        | nil => simp only [Values.cyclicSnapshot, CyclicReprList]
        | cons c cs ih =>
            rw [Values.cyclicSnapshot]
            exact ⟨hall 0 (by simp), ih (fun i hi => hall (i + 1) (by simpa using hi))⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

end BorrowCheck.LLBCA

end

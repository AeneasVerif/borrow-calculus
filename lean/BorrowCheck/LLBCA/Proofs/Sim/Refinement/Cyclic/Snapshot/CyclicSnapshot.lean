module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsOrdinary

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
/-- A finite physical pass, not an operational step by itself. The table is
    intended to contain source retained-payload images. Only cyclic payloads
    enable constructor exposure and synchronization of current shared views. -/
def Value.cyclicSnapshot (bases : LoanId → BC.Value) (hidden : Bool) : Value → Value
  | .lit l => .lit l
  | .var x v => .var x (v.cyclicSnapshot bases hidden)
  | .tuple vs => .tuple (Values.cyclicSnapshot bases hidden vs)
  | .box v => .box (v.cyclicSnapshot bases hidden)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p v => .mutBorrow ℓ α₀ α τ_p (v.cyclicSnapshot bases hidden)
  | .deadMutBorrow α τ_p τ_c v =>
      .deadMutBorrow α τ_p τ_c (Value.cyclicSnapshotOpt bases hidden v)
  | .cyclicMutBorrow ℓ α τ_p τ_c v =>
      .cyclicMutBorrow ℓ α τ_p τ_c (v.cyclicSnapshot bases true)
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α (v.cyclicSnapshot bases hidden) τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α (v.cyclicSnapshot bases hidden)
  | .shrLoan vis ℓ α v => .shrLoan vis ℓ α (v.cyclicSnapshot bases hidden)
  | .shrBorrow ℓ P α₀ τ₀ α τ => .shrBorrow ℓ P α₀ τ₀ α (if hidden then τ₀ else τ)
  | .deadShrBorrow α τ v => .deadShrBorrow α τ (Value.cyclicSnapshotOpt bases hidden v)
  | .bot v τ => .bot (Value.cyclicSnapshotOpt bases hidden v) τ
  | .adt T n cons αs τs vs =>
      .adt T n (cons || hidden) (if !cons && hidden then none else αs) τs
        (Values.cyclicSnapshot bases hidden vs)
  | .cyclicMutLoan vis ℓ α _ τs =>
      .cyclicMutLoan vis ℓ α (bases ℓ) (List.replicate τs.length (bases ℓ))
  | .resLoan vis ℓ α₀ α p c β₀ β f ts =>
      .resLoan vis ℓ α₀ α p (c.cyclicSnapshot bases hidden) β₀ β f ts
  | .resBorrow ℓ α₀ α p ts β₀ β f => .resBorrow ℓ α₀ α p ts β₀ β f
  | .activatedResLoan α p c β f v =>
      .activatedResLoan α p c β f (v.cyclicSnapshot bases hidden)
  | .activatedResBorrow α p β f v =>
      .activatedResBorrow α p β f (v.cyclicSnapshot bases hidden)
  | .cyclicResLoan vis ℓ β₀ β f ts c =>
      .cyclicResLoan vis ℓ β₀ β f ts (c.cyclicSnapshot bases true)
  | .cyclicResBorrow ℓ β₀ β f p ts => .cyclicResBorrow ℓ β₀ β f p ts
termination_by v => sizeOf v

def Values.cyclicSnapshot (bases : LoanId → BC.Value) (hidden : Bool) :
    List Value → List Value
  | [] => []
  | v :: vs => v.cyclicSnapshot bases hidden :: Values.cyclicSnapshot bases hidden vs
termination_by vs => sizeOf vs

def Value.cyclicSnapshotOpt (bases : LoanId → BC.Value) (hidden : Bool) :
    Option Value → Option Value
  | none => none
  | some v => some (v.cyclicSnapshot bases hidden)
termination_by v => sizeOf v
end

/-- Source-derived bounds for all cyclic bases of a physical value. No target
    typing, target invariant, or assumed refinement step occurs here. -/
def Value.SnapshotBounds (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (bases : LoanId → BC.Value) (v : Value) : Prop :=
  ∀ P vis ℓ α τ_f τs, Read v P (.cyclicMutLoan vis ℓ α τ_f τs) →
    (bases ℓ).WellFormed D Δ.toBC ∧ BC.Subtype D Δ.toBC Γ ∅ (bases ℓ) τ_f

theorem Value.SnapshotBounds.subread
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : LoanId → BC.Value} {v c : Value} {P : PathElems}
    (h : v.SnapshotBounds D Δ Γ bases) (hr : Read v P c) :
    c.SnapshotBounds D Δ Γ bases := by
  intro Q vis ℓ α τ_f τs hc
  exact h _ _ _ _ _ _ (hr.append hc)

theorem Values.cyclicSnapshot_length (bases : LoanId → BC.Value) (hidden : Bool)
    (vs : List Value) :
    (Values.cyclicSnapshot bases hidden vs).length = vs.length := by
  induction vs with
  | nil => simp only [Values.cyclicSnapshot]
  | cons v vs ih => simpa only [Values.cyclicSnapshot, List.length_cons] using congrArg Nat.succ ih

theorem Values.cyclicSnapshot_get
    (bases : LoanId → BC.Value) (hidden : Bool)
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
    {bases : LoanId → BC.Value} {hidden : Bool}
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
    (bases : LoanId → BC.Value) (hidden : Bool) :
    ∃ hidden', Read (v.cyclicSnapshot bases hidden) P (r.cyclicSnapshot bases hidden') := by
  induction h generalizing hidden with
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : LoanId → BC.Value} {v : Value}
    (hidden : Bool) (hb : v.SnapshotBounds D Δ Γ bases) :
    CyclicRepr.OrdinaryBases D Δ Γ v (v.cyclicSnapshot bases hidden) := by
  intro P vis ℓ α τ_f τs hr
  obtain ⟨hidden', hout⟩ := hr.cyclicSnapshot bases hidden
  rw [Value.cyclicSnapshot] at hout
  exact ⟨bases ℓ, hout, (hb _ _ _ _ _ _ hr).2⟩

/-- The source table bounds suffice for the semantic representation relation.
    Whole-binding checks and same-target cyclic pairs remain separate. -/
theorem Value.cyclicSnapshot_repr
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool}
    {bases : LoanId → BC.Value} (v : Value) (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ bases) :
    CyclicRepr D Δ Γ v (v.cyclicSnapshot bases hidden) := by
  rw [Value.cyclicSnapshot.eq_def]
  cases v with
  | resLoan vis ℓ α₀ α p c β₀ β f ts =>
      exact ⟨rfl, c.cyclicSnapshot_repr hidden hD hv.2.2.2.1
        (hb.subread (Read.resLoan rfl rfl (.base rfl rfl)))⟩
  | resBorrow ℓ α₀ α p ts β₀ β f => rfl
  | activatedResLoan α p c β f v =>
      exact ⟨rfl, v.cyclicSnapshot_repr hidden hD hv.2.2.1
        (hb.subread (Read.activatedResLoan rfl rfl (.base rfl rfl)))⟩
  | activatedResBorrow α p β f v =>
      exact ⟨rfl, v.cyclicSnapshot_repr hidden hD hv.2.1
        (hb.subread (Read.activatedResBorrow rfl rfl (.base rfl rfl)))⟩
  | cyclicResLoan vis ℓ β₀ β f ts c =>
      exact ⟨rfl, c.cyclicSnapshot_repr true hD hv.2.2.2.1
        (hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl)))⟩
  | cyclicResBorrow ℓ β₀ β f p ts => rfl
  | lit l => rfl
  | var x c =>
      obtain ⟨τ, hτ, hc, hrest⟩ := hv
      exact ⟨rfl, c.cyclicSnapshot_repr hidden hD hc
        (hb.subread (Read.var rfl rfl (.base rfl rfl)))⟩
  | mutLoan vis ℓ α₀ α τ_f τs => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      cases hidden with
      | false => exact ⟨rfl, rfl, rfl, rfl, rfl, .refl rfl⟩
      | true => exact ⟨rfl, rfl, rfl, rfl, rfl, hv.2.1⟩
  | box c =>
      exact c.cyclicSnapshot_repr hidden hD hv
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
  | mutBorrow ℓ α₀ α τ c =>
      exact ⟨rfl, rfl, rfl, rfl, c.cyclicSnapshot_repr hidden hD hv.2.2.1
        (hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl)))⟩
  | cyclicMutBorrow ℓ α τ_p τ_c c =>
      exact ⟨rfl, rfl, rfl, rfl, c.cyclicSnapshot_repr true hD hv.2.2.2.1
        (hb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)))⟩
  | virtualMutLoan α₀ α c τ_f τs =>
      exact ⟨rfl, rfl, rfl, rfl, c.cyclicSnapshot_repr hidden hD hv.1
        (hb.subread (Read.virtualMutLoan rfl rfl (.base rfl rfl)))⟩
  | fakeMutLoan α c =>
      exact ⟨rfl, c.cyclicSnapshot_repr hidden hD hv
        (hb.subread (Read.fakeMutLoan rfl rfl (.base rfl rfl)))⟩
  | shrLoan vis ℓ α c =>
      exact ⟨rfl, rfl, rfl, c.cyclicSnapshot_repr hidden hD hv.2
        (hb.subread (Read.shrLoan rfl rfl (.base rfl rfl)))⟩
  | deadMutBorrow α τ_p τ_c c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact ⟨rfl, rfl, rfl, trivial⟩
      | some c =>
          exact ⟨rfl, rfl, rfl, c.cyclicSnapshot_repr hidden hD hv.2.2.2.2.1
            (hb.subread (Read.deadMutBorrow rfl rfl (.base rfl rfl)))⟩
  | deadShrBorrow α τ c =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact ⟨rfl, rfl, trivial⟩
      | some c =>
          exact ⟨rfl, rfl, c.cyclicSnapshot_repr hidden hD hv.2.2.2.1
            (hb.subread (Read.deadShrBorrow rfl rfl (.base rfl rfl)))⟩
  | bot c τ =>
      dsimp only
      rw [Value.cyclicSnapshotOpt.eq_def]
      cases c with
      | none => exact ⟨rfl, trivial⟩
      | some c =>
          exact ⟨rfl, c.cyclicSnapshot_repr hidden hD hv.2.2.1
            (hb.subread (Read.bot rfl rfl (.base rfl rfl)))⟩
  | cyclicMutLoan vis ℓ α τ_f τs =>
      obtain ⟨hwBase, hbase⟩ := hb [] vis ℓ α τ_f τs (.base rfl rfl)
      have hs := hbase.toShared hD hwBase
      exact ⟨rfl, rfl, rfl, hs,
        (cyclic_future_uniform hD hv.2.2.1 hwBase hs hv.2.1).1⟩
  | tuple cs =>
      have hall : ∀ i (hi : i < cs.length),
          CyclicRepr D Δ Γ cs[i] (cs[i].cyclicSnapshot bases hidden) := by
        intro i hi
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        exact cs[i].cyclicSnapshot_repr hidden hD (Values.WellFormed.get hv i hi)
          (hb.subread
            (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      change CyclicReprList D Δ Γ cs (Values.cyclicSnapshot bases hidden cs)
      clear hv hb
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
        exact cs[i].cyclicSnapshot_repr hidden hD (Values.WellFormed.get hv.2.1 i hi)
          (hb.subread
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · cases hidden with
        | false => exact Or.inl ⟨by simp, by simp⟩
        | true =>
            cases cons with
            | false => exact Or.inr ⟨rfl, rfl, rfl⟩
            | true => exact Or.inl ⟨rfl, rfl⟩
      · clear hv hb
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

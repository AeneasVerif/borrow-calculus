module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsOrdinary
public import BorrowCheck.LLBCA.Proofs.Typing.BorrowCurrent

@[expose] public section

namespace BorrowCheck.LLBCA

theorem latestFuture_repeat_eq (τ : BC.Value) (n : Nat) :
    latestFuture τ (List.replicate n τ) = τ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

mutual
/-- A finite physical pass, not an operational step by itself. The table is
    intended to contain source retained-payload images. Only cyclic payloads
    enable constructor exposure, synchronization of current shared views, and
    materialization of activated annotations and reserved-borrow base-aligned suffixes. -/
def Value.cyclicSnapshot (bases : LoanId → BC.Value) (hidden : Bool) : Value → Value
  | .lit l => .lit l
  | .symbolic s lv => .symbolic s lv
  | .ifThenElse s b v τ => .ifThenElse s b (v.cyclicSnapshot bases hidden) τ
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
  | .resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      .resLoan res ℓ α₀ α p (c.cyclicSnapshot bases hidden) vis β₀ β f ts
  | .resBorrow res_b ℓ α₀ α p ts β₀ β f =>
      .resBorrow res_b ℓ α₀ α p (if hidden then List.replicate ts.length p else ts) β₀ β f
  | .activatedResLoan α p c β f v =>
      let w := v.cyclicSnapshot bases hidden
      .activatedResLoan α p c β (if hidden && β.isNone then w.toBC else f) w
  | .activatedResBorrow α p β f v =>
      let w := v.cyclicSnapshot bases hidden
      .activatedResBorrow α
        (if hidden && β.isSome then w.toBC.borrowCurrent.getD p else p)
        β f w
  | .cyclicResLoan vis ℓ β₀ β f ts c =>
      .cyclicResLoan vis ℓ β₀ β f ts (c.cyclicSnapshot bases true)
  | .cyclicResBorrow ℓ β₀ β f p ts =>
      .cyclicResBorrow ℓ β₀ β f p (if hidden then List.replicate ts.length p else ts)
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

/-- Source-derived cyclic-base bounds and readiness of live activated borrows.
    No target typing, target invariant, or assumed refinement step occurs here. -/
structure Value.SnapshotBounds (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (bases : LoanId → BC.Value) (v : Value) : Prop where
  cml : ∀ P vis ℓ α τ_f τs, Read v P (.cyclicMutLoan vis ℓ α τ_f τs) →
    (bases ℓ).WellFormed D Δ.toBC ∧ BC.Subtype D Δ.toBC Γ ∅ (bases ℓ) τ_f
  ready : ∀ {P : PathElems} {α : Option Lifetime} {β : Lifetime}
    {p f : BC.Value} {c : Value},
    Read v P (.activatedResBorrow α p (some β) f c) → BC.LftLive Γ β

instance : CoeFun (Value.SnapshotBounds D Δ Γ bases v)
    (fun _ => ∀ P vis ℓ α τ_f τs, Read v P (.cyclicMutLoan vis ℓ α τ_f τs) →
      (bases ℓ).WellFormed D Δ.toBC ∧ BC.Subtype D Δ.toBC Γ ∅ (bases ℓ) τ_f) :=
  ⟨Value.SnapshotBounds.cml⟩

theorem Value.SnapshotBounds.subread
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : LoanId → BC.Value} {v c : Value} {P : PathElems}
    (h : v.SnapshotBounds D Δ Γ bases) (hr : Read v P c) :
    c.SnapshotBounds D Δ Γ bases := by
  constructor
  · intro Q vis ℓ α τ_f τs hc
    exact h _ _ _ _ _ _ (hr.append hc)
  · intro Q α β p f d hc
    exact h.ready (hr.append hc)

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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {bases : LoanId → BC.Value} {v : Value}
    (hidden : Bool) (hb : v.SnapshotBounds D Δ Γ bases) :
    CyclicRepr.OrdinaryBases D Δ Γ v (v.cyclicSnapshot bases hidden) := by
  intro P vis ℓ α τ_f τs hr
  obtain ⟨hidden', hout⟩ := hr.cyclicSnapshot bases hidden
  rw [Value.cyclicSnapshot] at hout
  exact ⟨bases ℓ, hout, (hb _ _ _ _ _ _ hr).2⟩

private theorem snapshot_leaf_read {v r : Value} {P : PathElems}
    (hleaf : ∀ e, v.childAt e = none) (hr : Read v P r) : r = v := by
  cases P with
  | nil => exact hr.det (.base rfl rfl)
  | cons e P =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hr
      rw [hleaf] at hc
      cases hc

theorem Value.cyclicSnapshot_symbolic_counterexample (hidden : Bool) :
    let v : Value := .symbolic ⟨0⟩ ⟨false, .bool true⟩
    let bases : LoanId → BC.Value := fun _ => .lit .bool
    BC.DeclCtx.empty.WellFormed ∧
    v.WellFormed BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∅ false ∧
    (v.cyclicSnapshot bases hidden).WellFormed
      BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∅ false ∧
    v.SnapshotBounds BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty bases ∧
    ¬ CyclicRepr BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
      v (v.cyclicSnapshot bases hidden) := by
  refine ⟨?_, trivial, ?_, ?_, ?_⟩
  · simp [BC.DeclCtx.WellFormed, BC.DeclCtx.empty, BC.DeclCtx.HasTypeDecl, BC.DeclCtx.HasFunDecl]
  · simp only [Value.cyclicSnapshot, Value.WellFormed]
  · constructor
    · intro P vis ℓ α f ts hr
      have he := snapshot_leaf_read (by intro e; simp [Value.childAt]) hr
      cases he
    · intro P α β p f c hr
      have he := snapshot_leaf_read (by intro e; simp [Value.childAt]) hr
      cases he
  · simp [CyclicRepr]

theorem Value.cyclicSnapshot_conditional_counterexample (hidden : Bool) :
    let v : Value := .ifThenElse ⟨0⟩ true (.lit ⟨false, .bool true⟩) (.lit .bool)
    let bases : LoanId → BC.Value := fun _ => .lit .bool
    BC.DeclCtx.empty.WellFormed ∧
    v.WellFormed BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∅ false ∧
    (v.cyclicSnapshot bases hidden).WellFormed
      BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∅ false ∧
    v.SnapshotBounds BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty bases ∧
    ¬ CyclicRepr BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
      v (v.cyclicSnapshot bases hidden) := by
  let v : Value := .ifThenElse ⟨0⟩ true (.lit ⟨false, .bool true⟩) (.lit .bool)
  have hw : v.WellFormed BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∅ false := by
    refine ⟨trivial, by simp, .refl ?_⟩
    simp [Value.toBC, Literal.toBC, BC.Literal.Val.ty]
  have reads : ∀ {P r}, Read v P r →
      r = v ∨ r = .lit ⟨false, .bool true⟩ := by
    intro P r hr
    dsimp only [v] at hr ⊢
    cases hr with
    | base hp he => exact Or.inl he
    | ifThenElse hv hp hi =>
        cases hv
        exact Or.inr (snapshot_leaf_read (by intro e; simp [Value.childAt]) hi)
    | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv
    | cyclicMutBorrow hv | deadShrBorrow hv | virtualMutLoan hv | fakeMutLoan hv
    | shrLoan hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
    | cyclicResLoan hv | bot hv | fieldTuple hv | fieldAdt hv => cases hv
  refine ⟨?_, hw, ?_, ?_, ?_⟩
  · simp [BC.DeclCtx.WellFormed, BC.DeclCtx.empty, BC.DeclCtx.HasTypeDecl, BC.DeclCtx.HasFunDecl]
  · simpa only [Value.cyclicSnapshot] using hw
  · constructor
    · intro P vis ℓ α f ts hr
      rcases reads hr with he | he
      · simp [v] at he
      · cases he
    · intro P α β p f c hr
      rcases reads hr with he | he
      · simp [v] at he
      · cases he
  · simp [CyclicRepr]

/-- Recover representation from source bounds and the constructed local
    target WF. Whole-binding checks and same-target cyclic pairs remain separate. -/
theorem Value.cyclicSnapshot_repr_of_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool}
    {bases : LoanId → BC.Value} (v : Value) (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ Γ Α allow)
    (hw : (v.cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ bases) :
    CyclicRepr D Δ Γ v (v.cyclicSnapshot bases hidden) := by
  rw [Value.cyclicSnapshot.eq_def] at hw ⊢
  cases v with
  | symbolic | ifThenElse =>
      /- TODO(cyclicSnapshot_repr_of_wellFormed): the two complete counterexamples
         above satisfy source/target WF and both SnapshotBounds fields for
         either hidden mode. The faithful pass preserves these constructors,
         but frozen CyclicRepr rejects them. Do not extend the relation or
         strengthen SnapshotBounds silently to make this statement hold. -/
      sorry
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      exact ⟨rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.2.1 hw.2.2.2.1
        (hb.subread (Read.resLoan rfl rfl (.base rfl rfl)))⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f =>
      cases hidden with
      | false =>
          refine ⟨rfl, .inl rfl, ?_⟩
          clear hv hw hb
          induction ts with
          | nil => exact .nil
          | cons τ ts ih => exact .cons (.refl rfl) ih
      | true =>
          refine ⟨rfl, .inr rfl, ?_⟩
          have hbelow : ∀ τ ∈ ts, BC.SharedSubtype D Δ.toBC Γ p τ :=
            fun τ hτ => (hv.2.2.2.2.1.mem_subtype (.tail _ hτ)).toShared hD hv.2.2.2.2.2.2.1
          clear hv hw hb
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
              obtain ⟨c, hc, ht, hp⟩ :=
                (hdec.trans hv.2.2).borrowCurrent hD hw.2.1.toBC (hb.ready (.base rfl rfl))
              simpa only [hc, Option.getD_some, Bool.true_and, Option.isSome_some, ↓reduceIte] using hp
  | cyclicResLoan vis ℓ β₀ β f ts c =>
      exact ⟨rfl, c.cyclicSnapshot_repr_of_wellFormed true hD hv.2.2.2.1 hw.2.2.2.1
        (hb.subread (Read.cyclicResLoan rfl rfl (.base rfl rfl)))⟩
  | cyclicResBorrow ℓ β₀ β f p ts =>
      cases hidden with
      | false =>
          refine ⟨rfl, .refl rfl, .inl rfl, ?_⟩
          clear hv hw hb
          induction ts with
          | nil => exact .nil
          | cons τ ts ih => exact .cons (.refl rfl) ih
      | true =>
          refine ⟨rfl, .refl rfl, .inr rfl, ?_⟩
          have hbelow : ∀ τ ∈ ts, BC.SharedSubtype D Δ.toBC Γ p τ :=
            fun τ hτ => (hv.2.2.1.mem_subtype (.tail _ hτ)).toShared hD hv.2.2.2.2.1
          clear hv hw hb
          induction ts with
          | nil => exact .nil
          | cons τ ts ih =>
              exact .cons (hbelow τ (by simp))
                (ih (fun σ hσ => hbelow σ (by simp [hσ])))
  | lit l => rfl
  | var x c =>
      obtain ⟨τ, hτ, hc, hrest⟩ := hv
      obtain ⟨τ', hτ', hc', hrest'⟩ := hw
      exact ⟨rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hc hc'
        (hb.subread (Read.var rfl rfl (.base rfl rfl)))⟩
  | mutLoan vis ℓ α₀ α τ_f τs => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | shrBorrow ℓ P α₀ τ₀ α τ =>
      cases hidden with
      | false => exact ⟨rfl, rfl, rfl, rfl, rfl, .refl rfl⟩
      | true => exact ⟨rfl, rfl, rfl, rfl, rfl, hv.2.1⟩
  | box c =>
      exact c.cyclicSnapshot_repr_of_wellFormed hidden hD hv hw
        (hb.subread (Read.derefBox rfl rfl (.base rfl rfl)))
  | mutBorrow ℓ α₀ α τ c =>
      exact ⟨rfl, rfl, rfl, rfl, c.cyclicSnapshot_repr_of_wellFormed hidden hD hv.2.2.1 hw.2.2.1
        (hb.subread (Read.derefMutBorrow rfl rfl (.base rfl rfl)))⟩
  | cyclicMutBorrow ℓ α τ_p τ_c c =>
      exact ⟨rfl, rfl, rfl, rfl, c.cyclicSnapshot_repr_of_wellFormed true hD hv.2.2.2.1 hw.2.2.2.1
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
        have hi' : i < (Values.cyclicSnapshot bases hidden cs).length := by
          simpa only [Values.cyclicSnapshot_length] using hi
        have hwi := Values.WellFormed.get hw i hi'
        rw [Values.cyclicSnapshot_get bases hidden cs i hi] at hwi
        exact cs[i].cyclicSnapshot_repr_of_wellFormed hidden hD (Values.WellFormed.get hv i hi) hwi
          (hb.subread
            (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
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
          (hb.subread
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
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

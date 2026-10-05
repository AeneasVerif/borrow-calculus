module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotRead

@[expose] public section

namespace BorrowCheck.LLBCA

def Value.cyclicSnapshots (tables : List (LoanId → BC.Value)) (hidden : Bool)
    (v : Value) : Value :=
  tables.foldl (fun v bases => v.cyclicSnapshot bases hidden) v

def Env.cyclicSnapshots (tables : List (LoanId → BC.Value)) (Ω : Env) : Env :=
  tables.foldl (fun Ω bases => Ω.cyclicSnapshot bases) Ω

def Env.SnapshotTable (Ω : Env) (bases : LoanId → BC.Value) : Prop :=
  ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {c : Value},
    EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) → bases ℓ = c.toBC

/-- Explicit finite snapshot data. Each table refers to its own source;
    full invariants and operational steps are proved from these equations. -/
inductive Env.SnapshotTables : Env → List (LoanId → BC.Value) → Prop where
  | nil : ∀ {Ω : Env} {tables : List (LoanId → BC.Value)},
      tables = [] → SnapshotTables Ω tables
  | cons : ∀ {Ω : Env} {tables : List (LoanId → BC.Value)}
      {bases : LoanId → BC.Value} {tail : List (LoanId → BC.Value)},
      tables = bases :: tail →
      Ω.SnapshotTable bases →
      (Ω.cyclicSnapshot bases).SnapshotTables tail →
      Ω.SnapshotTables tables

theorem Value.cyclicSnapshots_cons
    (bases : LoanId → BC.Value) (tables : List (LoanId → BC.Value))
    (hidden : Bool) (v : Value) :
    v.cyclicSnapshots (bases :: tables) hidden =
      (v.cyclicSnapshot bases hidden).cyclicSnapshots tables hidden := rfl

theorem Value.cyclicSnapshots_snoc
    (tables : List (LoanId → BC.Value)) (bases : LoanId → BC.Value)
    (hidden : Bool) (v : Value) :
    v.cyclicSnapshots (tables ++ [bases]) hidden =
      (v.cyclicSnapshots tables hidden).cyclicSnapshot bases hidden := by
  simp only [Value.cyclicSnapshots, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem Env.cyclicSnapshots_cons
    (bases : LoanId → BC.Value) (tables : List (LoanId → BC.Value)) (Ω : Env) :
    Ω.cyclicSnapshots (bases :: tables) =
      (Ω.cyclicSnapshot bases).cyclicSnapshots tables := rfl

theorem Env.cyclicSnapshots_snoc
    (tables : List (LoanId → BC.Value)) (bases : LoanId → BC.Value) (Ω : Env) :
    Ω.cyclicSnapshots (tables ++ [bases]) =
      (Ω.cyclicSnapshots tables).cyclicSnapshot bases := by
  simp only [Env.cyclicSnapshots, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem Value.cyclicSnapshots_shrLoan
    (tables : List (LoanId → BC.Value)) (hidden vis : Bool)
    (ℓ : LoanId) (α : Option Lifetime) (v : Value) :
    (Value.shrLoan vis ℓ α v).cyclicSnapshots tables hidden =
      .shrLoan vis ℓ α (v.cyclicSnapshots tables hidden) := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _

theorem Value.cyclicSnapshots_fakeMutLoan
    (tables : List (LoanId → BC.Value)) (hidden : Bool)
    (α : Option Lifetime) (v : Value) :
    (Value.fakeMutLoan α v).cyclicSnapshots tables hidden =
      .fakeMutLoan α (v.cyclicSnapshots tables hidden) := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _

theorem Value.cyclicSnapshots_cmb
    (tables : List (LoanId → BC.Value)) (hidden : Bool)
    (ℓ : LoanId) (α : Option Lifetime) (τ_p τ_c : BC.Value) (v : Value) :
    (Value.cyclicMutBorrow ℓ Α_c α τ_p τ_c v).cyclicSnapshots tables hidden =
      .cyclicMutBorrow ℓ Α_c α τ_p τ_c (v.cyclicSnapshots tables true) := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _

theorem Value.cyclicSnapshots_deadMutBorrow
    (tables : List (LoanId → BC.Value)) (hidden : Bool)
    (α : Option Lifetime) (τ_p τ_c : BC.Value) (v : Value) :
    (Value.deadMutBorrow α τ_p τ_c (some v)).cyclicSnapshots tables hidden =
      .deadMutBorrow α τ_p τ_c (some (v.cyclicSnapshots tables hidden)) := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot, Value.cyclicSnapshotOpt]
      exact ih _

theorem Value.cyclicSnapshots_deadShrBorrow
    (tables : List (LoanId → BC.Value)) (hidden : Bool)
    (α : Option Lifetime) (τ : BC.Value) (v : Value) :
    (Value.deadShrBorrow α τ (some v)).cyclicSnapshots tables hidden =
      .deadShrBorrow α τ (some (v.cyclicSnapshots tables hidden)) := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot, Value.cyclicSnapshotOpt]
      exact ih _

theorem Value.cyclicSnapshots_virtualMutLoan
    (tables : List (LoanId → BC.Value)) (hidden : Bool)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value) (v : Value) :
    (Value.virtualMutLoan α₀ α v τ_f τs).cyclicSnapshots tables hidden =
      .virtualMutLoan α₀ α (v.cyclicSnapshots tables hidden) τ_f τs := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _

theorem Value.cyclicSnapshots_bot
    (tables : List (LoanId → BC.Value)) (hidden : Bool)
    (τ : BC.Value) (v : Value) :
    (Value.bot (some v) τ).cyclicSnapshots tables hidden =
      .bot (some (v.cyclicSnapshots tables hidden)) τ := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot, Value.cyclicSnapshotOpt]
      exact ih _

theorem Value.cyclicSnapshots_activatedResLoan
    (tables : List (LoanId → BC.Value)) (hidden : Bool)
    (α : Option Lifetime) (p c : BC.Value) (β : Option Lifetime) (f : BC.Value) (v : Value) :
    (Value.activatedResLoan α p c β f v).cyclicSnapshots tables hidden =
      .activatedResLoan α p c β
        (if hidden && β.isNone && !tables.isEmpty then
          (v.cyclicSnapshots tables hidden).toBC else f)
        (v.cyclicSnapshots tables hidden) := by
  induction tables generalizing f v with
  | nil => simp [Value.cyclicSnapshots]
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      rw [ih]
      cases hidden with
      | false => simp [Value.cyclicSnapshots_cons]
      | true =>
          cases β with
          | some β => simp [Value.cyclicSnapshots_cons]
          | none =>
              cases tables with
              | nil => simp [Value.cyclicSnapshots]
              | cons next rest => simp [Value.cyclicSnapshots_cons]

theorem Value.cyclicSnapshots_activatedResBorrow
    (tables : List (LoanId → BC.Value)) (hidden : Bool)
    (α : Option Lifetime) (p : BC.Value) (β : Option Lifetime) (f : BC.Value) (v : Value) :
    ∃ p', (Value.activatedResBorrow α p β f v).cyclicSnapshots tables hidden =
      .activatedResBorrow α p' β f (v.cyclicSnapshots tables hidden) := by
  induction tables generalizing p v with
  | nil => exact ⟨p, rfl⟩
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _ _

theorem Value.cyclicSnapshots_cml
    (tables : List (LoanId → BC.Value)) (hidden vis : Bool)
    (ℓ : LoanId) (α : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    ∃ σ σs, (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).cyclicSnapshots tables hidden =
      .cyclicMutLoan vis ℓ Α_c α σ σs := by
  induction tables generalizing τ_f τs with
  | nil => exact ⟨τ_f, τs, rfl⟩
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _ _

theorem EnvRead.cyclicSnapshots_retained
    {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (hh : PathElem.cycle ∈ π.projs) (tables : List (LoanId → BC.Value)) :
    EnvRead (Ω.cyclicSnapshots tables) π (v.cyclicSnapshots tables true) := by
  induction tables generalizing Ω v with
  | nil => exact h
  | cons bases tables ih =>
      have hr := h.cyclicSnapshot_retained hh bases
      exact ih hr

theorem EnvRead.cyclicSnapshots
    {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (tables : List (LoanId → BC.Value)) :
    EnvRead (Ω.cyclicSnapshots tables) π
      (v.cyclicSnapshots tables (Ω.snapshotPathMode π)) := by
  induction tables generalizing Ω v with
  | nil => exact h
  | cons bases tables ih =>
      simpa only [Env.cyclicSnapshots_cons, Value.cyclicSnapshots_cons,
        h.snapshotPathMode_snapshot bases] using ih (h.cyclicSnapshot bases)

theorem EnvRead.cyclicSnapshots_cmb
    {Ω : Env} {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} {v : Value}
    (h : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p τ_c v))
    (tables : List (LoanId → BC.Value)) :
    EnvRead (Ω.cyclicSnapshots tables) π
      (.cyclicMutBorrow ℓ Α_c α τ_p τ_c (v.cyclicSnapshots tables true)) := by
  induction tables generalizing Ω v with
  | nil => exact h
  | cons bases tables ih => exact ih (h.cyclicSnapshot_cmb bases)

theorem Env.SnapshotTables.snoc
    {Ω : Env} {tables : List (LoanId → BC.Value)} {bases : LoanId → BC.Value}
    (h : Ω.SnapshotTables tables)
    (hb : (Ω.cyclicSnapshots tables).SnapshotTable bases) :
    Ω.SnapshotTables (tables ++ [bases]) := by
  induction h with
  | nil heq =>
      subst heq
      exact .cons rfl hb (.nil rfl)
  | cons heq hs ht ih =>
      subst heq
      exact .cons rfl hs (ih hb)

theorem Env.SnapshotTables.refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {tables : List (LoanId → BC.Value)}
    (h : Ω.SnapshotTables tables)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Refine D Δ Γ Ω (Ω.cyclicSnapshots tables) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshots tables) ∧
      (Ω.cyclicSnapshots tables).toBC = Ω.toBC := by
  induction h with
  | nil heq =>
      subst heq
      exact ⟨.refl rfl, hinv, rfl⟩
  | @cons source tables bases tail heq hs ht ih =>
      subst heq
      obtain ⟨hr, hi⟩ := hinv.cyclicSnapshotPrefix_refines hs source.bindings.length
      obtain ⟨hv, himages⟩ := hinv.cyclicSnapshotPrefix_views hs source.bindings.length
      have hbc := himages.toBC_eq (source.cyclicSnapshotPrefix_frameLength bases _)
      obtain ⟨hr', hi', hbc'⟩ := ih hi
      exact ⟨hr.trans hr', hi', hbc'.trans hbc⟩

end BorrowCheck.LLBCA

end

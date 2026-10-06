module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotRead

@[expose] public section

namespace BorrowCheck.LLBCA

noncomputable def Value.cyclicSnapshots (tables : List SnapTable) (hidden : Bool)
    (A : BC.LftSet) (v : Value) : Value :=
  tables.foldl (fun v bases => v.cyclicSnapshot bases hidden A) v

noncomputable def Env.cyclicSnapshots (tables : List SnapTable) (Ω : Env) : Env :=
  tables.foldl (fun Ω bases => Ω.cyclicSnapshot bases) Ω

/-- A latest future through a replicated suffix is the base or the replicated view. -/
theorem latestFuture_replicate_cases (b r : BC.Value) (n : Nat) :
    latestFuture b (List.replicate n r) = b ∨ latestFuture b (List.replicate n r) = r := by
  cases n with
  | zero => exact .inl rfl
  | succ n =>
      exact .inr (by simp only [List.replicate_succ, latestFuture, latestFuture_repeat_eq])

/-- Explicit finite snapshot data. Each table refers to its own source;
    full invariants and operational steps are proved from these facts. -/
inductive Env.SnapshotTables (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env → List SnapTable → Prop where
  | nil : ∀ {Ω : Env} {tables : List SnapTable},
      tables = [] → SnapshotTables D Δ Γ Ω tables
  | cons : ∀ {Ω : Env} {tables : List SnapTable}
      {bases : SnapTable} {tail : List SnapTable},
      tables = bases :: tail →
      Ω.SnapshotTable D Δ Γ bases →
      (Ω.cyclicSnapshot bases).SnapshotTables D Δ Γ tail →
      Ω.SnapshotTables D Δ Γ tables

theorem Value.cyclicSnapshots_cons
    (bases : SnapTable) (tables : List SnapTable)
    (hidden : Bool) (A : BC.LftSet) (v : Value) :
    v.cyclicSnapshots (bases :: tables) hidden A =
      (v.cyclicSnapshot bases hidden A).cyclicSnapshots tables hidden A := rfl

theorem Value.cyclicSnapshots_snoc
    (tables : List SnapTable) (bases : SnapTable)
    (hidden : Bool) (A : BC.LftSet) (v : Value) :
    v.cyclicSnapshots (tables ++ [bases]) hidden A =
      (v.cyclicSnapshots tables hidden A).cyclicSnapshot bases hidden A := by
  simp only [Value.cyclicSnapshots, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem Env.cyclicSnapshots_cons
    (bases : SnapTable) (tables : List SnapTable) (Ω : Env) :
    Ω.cyclicSnapshots (bases :: tables) =
      (Ω.cyclicSnapshot bases).cyclicSnapshots tables := rfl

theorem Env.cyclicSnapshots_snoc
    (tables : List SnapTable) (bases : SnapTable) (Ω : Env) :
    Ω.cyclicSnapshots (tables ++ [bases]) =
      (Ω.cyclicSnapshots tables).cyclicSnapshot bases := by
  simp only [Env.cyclicSnapshots, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem Value.cyclicSnapshots_shrLoan
    (tables : List SnapTable) (hidden vis : Bool) (A : BC.LftSet)
    (ℓ : LoanId) (α : Option Lifetime) (v : Value) :
    (Value.shrLoan vis ℓ α v).cyclicSnapshots tables hidden A =
      .shrLoan vis ℓ α (v.cyclicSnapshots tables hidden (if vis then insert α A else A)) := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _

theorem Value.cyclicSnapshots_fakeMutLoan
    (tables : List SnapTable) (hidden : Bool) (A : BC.LftSet)
    (α : Option Lifetime) (v : Value) :
    (Value.fakeMutLoan α v).cyclicSnapshots tables hidden A =
      .fakeMutLoan α (v.cyclicSnapshots tables hidden A) := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _

theorem Value.cyclicSnapshots_cmb
    (tables : List SnapTable) (hidden : Bool) (A : BC.LftSet)
    (ℓ : LoanId) (α : Option Lifetime) (τ_p τ_c : BC.Value) (v : Value) :
    (Value.cyclicMutBorrow ℓ Α_c α τ_p τ_c v).cyclicSnapshots tables hidden A =
      .cyclicMutBorrow ℓ Α_c α τ_p τ_c (v.cyclicSnapshots tables true Α_c) := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _

theorem Value.cyclicSnapshots_deadMutBorrow
    (tables : List SnapTable) (hidden : Bool) (A : BC.LftSet)
    (α : Option Lifetime) (τ_p τ_c : BC.Value) (v : Value) :
    (Value.deadMutBorrow α τ_p τ_c (some v)).cyclicSnapshots tables hidden A =
      .deadMutBorrow α τ_p τ_c (some (v.cyclicSnapshots tables hidden A)) := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot, Value.cyclicSnapshotOpt]
      exact ih _

theorem Value.cyclicSnapshots_deadShrBorrow
    (tables : List SnapTable) (hidden : Bool) (A : BC.LftSet)
    (α : Option Lifetime) (τ : BC.Value) (v : Value) :
    (Value.deadShrBorrow α τ (some v)).cyclicSnapshots tables hidden A =
      .deadShrBorrow α τ (some (v.cyclicSnapshots tables hidden A)) := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot, Value.cyclicSnapshotOpt]
      exact ih _

theorem Value.cyclicSnapshots_virtualMutLoan
    (tables : List SnapTable) (hidden : Bool) (A : BC.LftSet)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value) (v : Value) :
    (Value.virtualMutLoan α₀ α v τ_f τs).cyclicSnapshots tables hidden A =
      .virtualMutLoan α₀ α (v.cyclicSnapshots tables hidden A) τ_f τs := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _

theorem Value.cyclicSnapshots_bot
    (tables : List SnapTable) (hidden : Bool) (A : BC.LftSet)
    (τ : BC.Value) (v : Value) :
    (Value.bot (some v) τ).cyclicSnapshots tables hidden A =
      .bot (some (v.cyclicSnapshots tables hidden A)) τ := by
  induction tables generalizing v with
  | nil => rfl
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot, Value.cyclicSnapshotOpt]
      exact ih _

theorem Value.cyclicSnapshots_activatedResLoan
    (tables : List SnapTable) (hidden : Bool) (A : BC.LftSet)
    (α : Option Lifetime) (p c : BC.Value) (β : Option Lifetime) (f : BC.Value) (v : Value) :
    ∃ f', (Value.activatedResLoan α p c β f v).cyclicSnapshots tables hidden A =
      .activatedResLoan α p c β f' (v.cyclicSnapshots tables hidden A) := by
  induction tables generalizing f v with
  | nil => exact ⟨f, rfl⟩
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _ _

theorem Value.cyclicSnapshots_activatedResBorrow
    (tables : List SnapTable) (hidden : Bool) (A : BC.LftSet)
    (α : Option Lifetime) (p : BC.Value) (β : Option Lifetime) (f : BC.Value) (v : Value) :
    ∃ p', (Value.activatedResBorrow α p β f v).cyclicSnapshots tables hidden A =
      .activatedResBorrow α p' β f (v.cyclicSnapshots tables hidden A) := by
  induction tables generalizing p v with
  | nil => exact ⟨p, rfl⟩
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _ _

theorem Value.cyclicSnapshots_cml
    (tables : List SnapTable) (hidden vis : Bool) (A : BC.LftSet)
    (ℓ : LoanId) (α : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    ∃ σ σs, (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).cyclicSnapshots tables hidden A =
      .cyclicMutLoan vis ℓ Α_c α σ σs := by
  induction tables generalizing τ_f τs with
  | nil => exact ⟨τ_f, τs, rfl⟩
  | cons bases tables ih =>
      rw [Value.cyclicSnapshots_cons, Value.cyclicSnapshot]
      exact ih _ _

/-- A shape kept by the pass and by its realizations survives a series of passes. -/
theorem EnvRead.cyclicSnapshots_shape {Ω : Env} {π : Path} {v : Value}
    (P : Value → Prop)
    (hP : ∀ (bases : SnapTable) (mode : Bool) (A : BC.LftSet) (v r : Value), P v →
      Value.RealizedStar bases.decls bases.ctx (v.cyclicSnapshot bases mode A) r → P r)
    (h : EnvRead Ω π v) (hv : P v) (tables : List SnapTable) :
    ∃ w, EnvRead (Ω.cyclicSnapshots tables) π w ∧ P w := by
  induction tables generalizing Ω v with
  | nil => exact ⟨v, h, hv⟩
  | cons bases tables ih =>
      obtain ⟨r, hr, hstar⟩ := h.cyclicSnapshot bases
      exact ih hr (hP bases _ _ v r hv hstar)

theorem EnvRead.cyclicSnapshots_shrLoan {Ω : Env} {π : Path} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {c : Value} (h : EnvRead Ω π (.shrLoan vis ℓ α c))
    (tables : List SnapTable) :
    ∃ vis' c', EnvRead (Ω.cyclicSnapshots tables) π (.shrLoan vis' ℓ α c') ∧
      (vis' = vis ∨ vis' = false) := by
  obtain ⟨w, hw, vis', c', rfl, hvis⟩ := h.cyclicSnapshots_shape
    (fun r => ∃ vis' c', r = .shrLoan vis' ℓ α c' ∧ (vis' = vis ∨ vis' = false))
    (by
      intro bases mode A v r ⟨vis₁, c₁, hv, hvis₁⟩ hstar
      subst hv
      simp only [Value.cyclicSnapshot] at hstar
      obtain ⟨vis₂, c₂, rfl, hvis₂⟩ := Value.RealizedStar.inv_shrLoan hstar
      refine ⟨vis₂, c₂, rfl, ?_⟩
      rcases hvis₂ with rfl | rfl
      · exact hvis₁
      · exact .inr rfl)
    ⟨vis, c, rfl, .inl rfl⟩ tables
  exact ⟨vis', c', hw, hvis⟩

theorem EnvRead.cyclicSnapshots_fakeMutLoan {Ω : Env} {π : Path} {α : Option Lifetime}
    {c : Value} (h : EnvRead Ω π (.fakeMutLoan α c)) (tables : List SnapTable) :
    ∃ c', EnvRead (Ω.cyclicSnapshots tables) π (.fakeMutLoan α c') := by
  obtain ⟨w, hw, c', rfl⟩ := h.cyclicSnapshots_shape (fun r => ∃ c', r = .fakeMutLoan α c')
    (by
      intro bases mode A v r ⟨c₁, hv⟩ hstar
      subst hv
      simp only [Value.cyclicSnapshot] at hstar
      exact Value.RealizedStar.inv_fakeMutLoan hstar)
    ⟨c, rfl⟩ tables
  exact ⟨c', hw⟩

theorem EnvRead.cyclicSnapshots_virtualMutLoan {Ω : Env} {π : Path} {α₀ α : Lifetime}
    {c : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (h : EnvRead Ω π (.virtualMutLoan α₀ α c τ_f τs)) (tables : List SnapTable) :
    ∃ c' τs', EnvRead (Ω.cyclicSnapshots tables) π (.virtualMutLoan α₀ α c' τ_f τs') := by
  obtain ⟨w, hw, c', τs', rfl⟩ := h.cyclicSnapshots_shape
    (fun r => ∃ c' τs', r = .virtualMutLoan α₀ α c' τ_f τs')
    (by
      intro bases mode A v r ⟨c₁, τs₁, hv⟩ hstar
      subst hv
      simp only [Value.cyclicSnapshot] at hstar
      exact Value.RealizedStar.inv_virtualMutLoan hstar)
    ⟨c, τs, rfl⟩ tables
  exact ⟨c', τs', hw⟩

theorem EnvRead.cyclicSnapshots_activatedResBorrow {Ω : Env} {π : Path}
    {α β : Option Lifetime} {p f : BC.Value} {c : Value}
    (h : EnvRead Ω π (.activatedResBorrow α p β f c)) (tables : List SnapTable) :
    ∃ p' c', EnvRead (Ω.cyclicSnapshots tables) π (.activatedResBorrow α p' β f c') := by
  obtain ⟨w, hw, p', c', rfl⟩ := h.cyclicSnapshots_shape
    (fun r => ∃ p' c', r = .activatedResBorrow α p' β f c')
    (by
      intro bases mode A v r ⟨p₁, c₁, hv⟩ hstar
      subst hv
      simp only [Value.cyclicSnapshot] at hstar
      exact Value.RealizedStar.inv_activatedResBorrow hstar)
    ⟨p, c, rfl⟩ tables
  exact ⟨p', c', hw⟩

theorem EnvRead.cyclicSnapshots_activatedResLoan {Ω : Env} {π : Path}
    {α β : Option Lifetime} {p cur f : BC.Value} {c : Value}
    (h : EnvRead Ω π (.activatedResLoan α p cur β f c)) (tables : List SnapTable) :
    ∃ f' c', EnvRead (Ω.cyclicSnapshots tables) π (.activatedResLoan α p cur β f' c') := by
  obtain ⟨w, hw, f', c', rfl⟩ := h.cyclicSnapshots_shape
    (fun r => ∃ f' c', r = .activatedResLoan α p cur β f' c')
    (by
      intro bases mode A v r ⟨f₁, c₁, hv⟩ hstar
      subst hv
      simp only [Value.cyclicSnapshot] at hstar
      obtain ⟨f₂, rfl, -⟩ := Value.RealizedStar.inv_activatedResLoan hstar
      exact ⟨f₂, _, rfl⟩)
    ⟨f, c, rfl⟩ tables
  exact ⟨f', c', hw⟩

theorem EnvRead.cyclicSnapshots_deadMutBorrow {Ω : Env} {π : Path}
    {α : Option Lifetime} {τ_p τ_c : BC.Value} {c : Value}
    (h : EnvRead Ω π (.deadMutBorrow α τ_p τ_c (some c))) (tables : List SnapTable) :
    ∃ c', EnvRead (Ω.cyclicSnapshots tables) π (.deadMutBorrow α τ_p τ_c (some c')) := by
  obtain ⟨w, hw, c', rfl⟩ := h.cyclicSnapshots_shape
    (fun r => ∃ c', r = .deadMutBorrow α τ_p τ_c (some c'))
    (by
      intro bases mode A v r ⟨c₁, hv⟩ hstar
      subst hv
      simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt] at hstar
      exact ⟨_, Value.RealizedStar.inv_deadMutBorrow hstar⟩)
    ⟨c, rfl⟩ tables
  exact ⟨c', hw⟩

theorem EnvRead.cyclicSnapshots_deadShrBorrow {Ω : Env} {π : Path}
    {α : Option Lifetime} {τ : BC.Value} {c : Value}
    (h : EnvRead Ω π (.deadShrBorrow α τ (some c))) (tables : List SnapTable) :
    ∃ c', EnvRead (Ω.cyclicSnapshots tables) π (.deadShrBorrow α τ (some c')) := by
  obtain ⟨w, hw, c', rfl⟩ := h.cyclicSnapshots_shape
    (fun r => ∃ c', r = .deadShrBorrow α τ (some c'))
    (by
      intro bases mode A v r ⟨c₁, hv⟩ hstar
      subst hv
      simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt] at hstar
      exact ⟨_, Value.RealizedStar.inv_deadShrBorrow hstar⟩)
    ⟨c, rfl⟩ tables
  exact ⟨c', hw⟩

theorem EnvRead.cyclicSnapshots_bot {Ω : Env} {π : Path} {τ : BC.Value} {c : Value}
    (h : EnvRead Ω π (.bot (some c) τ)) (tables : List SnapTable) :
    ∃ c', EnvRead (Ω.cyclicSnapshots tables) π (.bot (some c') τ) := by
  obtain ⟨w, hw, c', rfl⟩ := h.cyclicSnapshots_shape
    (fun r => ∃ c', r = .bot (some c') τ)
    (by
      intro bases mode A v r ⟨c₁, hv⟩ hstar
      subst hv
      simp only [Value.cyclicSnapshot, Value.cyclicSnapshotOpt] at hstar
      exact ⟨_, Value.RealizedStar.inv_bot hstar⟩)
    ⟨c, rfl⟩ tables
  exact ⟨c', hw⟩

theorem EnvRead.cyclicSnapshots_cml {Ω : Env} {π : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) (tables : List SnapTable) :
    ∃ σ σs, EnvRead (Ω.cyclicSnapshots tables) π (.cyclicMutLoan vis ℓ Α_c α σ σs) := by
  obtain ⟨w, hw, σ, σs, rfl⟩ := h.cyclicSnapshots_shape
    (fun r => ∃ σ σs, r = .cyclicMutLoan vis ℓ Α_c α σ σs)
    (by
      intro bases mode A v r ⟨σ₁, σs₁, hv⟩ hstar
      subst hv
      simp only [Value.cyclicSnapshot] at hstar
      obtain ⟨σs₂, rfl, -⟩ := Value.RealizedStar.inv_cyclicMutLoan hstar
      exact ⟨_, _, rfl⟩)
    ⟨τ_f, τs, rfl⟩ tables
  exact ⟨σ, σs, hw⟩

theorem EnvRead.cyclicSnapshots_cmb
    {Ω : Env} {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} {v : Value}
    (h : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p τ_c v))
    (tables : List SnapTable) :
    EnvRead (Ω.cyclicSnapshots tables) π
      (.cyclicMutBorrow ℓ Α_c α τ_p τ_c (v.cyclicSnapshots tables true Α_c)) := by
  induction tables generalizing Ω v with
  | nil => exact h
  | cons bases tables ih => exact ih (h.cyclicSnapshot_cmb bases)

theorem Env.SnapshotTables.ctx
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {tables : List SnapTable}
    (h : Ω.SnapshotTables D Δ Γ tables) : ∀ bases ∈ tables, bases.ctx = Γ := by
  induction h with
  | nil heq =>
      subst heq
      intro bases hb
      cases hb
  | cons heq hs ht ih =>
      subst heq
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hm
      · exact hs.ctx
      · exact ih b hm

theorem Env.SnapshotTables.snoc
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {tables : List SnapTable} {bases : SnapTable}
    (h : Ω.SnapshotTables D Δ Γ tables)
    (hb : (Ω.cyclicSnapshots tables).SnapshotTable D Δ Γ bases) :
    Ω.SnapshotTables D Δ Γ (tables ++ [bases]) := by
  induction h with
  | nil heq =>
      subst heq
      exact .cons rfl hb (.nil rfl)
  | cons heq hs ht ih =>
      subst heq
      exact .cons rfl hs (ih hb)

theorem Env.SnapshotTables.refines
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {tables : List SnapTable}
    (h : Ω.SnapshotTables D Δ Γ tables)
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

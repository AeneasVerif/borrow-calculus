module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotLocal
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ReservedEndpointTransport

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The source facts about one snapshot table: `base ℓ` is the payload image of
    the cyclic mutable borrow `ℓ`, and the rollback views are erasures, at the
    sequence's own environment index, lying below the latest future at `∅`. -/
structure Env.SnapshotTable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env)
    (bases : SnapTable) : Prop where
  cmb : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c : Value},
    EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) → bases ℓ = c.toBC
  cml : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    BC.SnapErasure D Γ (Ω.alphaAt Γ π) (bases ℓ) (bases.lview ℓ) ∧
      BC.Subtype D Δ.toBC Γ ∅ (bases.lview ℓ) (latestFuture τ_f τs)
  rb : ∀ {π : Path} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Value}
    {ts : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Value},
    EnvRead Ω π (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) →
    BC.SnapErasure D Γ (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π)) p
        (bases.bview ℓ) ∧
      BC.Subtype D Δ.toBC Γ ∅ (bases.bview ℓ) (latestFuture p ts)
  crb : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value},
    EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
    BC.SnapErasure D Γ (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π)) p
        (bases.bview ℓ) ∧
      BC.Subtype D Δ.toBC Γ ∅ (bases.bview ℓ) (latestFuture p ts)
  ctx : bases.ctx = Γ
  erase : ∀ F x y, BC.SnapErasure D Γ F x (bases.erase F x y)
  eraseLe : ∀ F x y, BC.Subtype D Δ.toBC Γ F x y → x.WellFormed D Δ.toBC →
    BC.Subtype D Δ.toBC Γ ∅ (bases.erase F x y) y
  decls : bases.decls = D
  realizeLe : ∀ {A : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {γs : List (Option Lifetime)}
    {k : Nat} {s : Value}
    {φ : BC.Value}, D.HasTypeDecl T T_d → (T_d.fieldTypes n αs τs γs)[k]? = some φ →
    s.WellFormed D Δ Γ A true → s.Exposed → BC.Subtype D Δ.toBC Γ A s.toBC φ →
    s.toBC.LCv [] → φ.LCv [] →
    BC.Subtype D Δ.toBC Γ ∅ (bases.realize A T n αs τs γs k s).toBC φ ∧
      (bases.realize A T n αs τs γs k s).WellFormed D Δ Γ A true

instance : CoeFun (Env.SnapshotTable D Δ Γ Ω bases)
    (fun _ => ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) → bases ℓ = c.toBC) :=
  ⟨Env.SnapshotTable.cmb⟩

/-- A stored future view decreases plainly from the base of its sequence. -/
theorem storedView_plain {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ τ') :
    BC.Subtype D Δ.toBC Γ Α τ τ' := by
  -- TODO(exadt-w3): the stored future-view sequences (`subtypeSequence`) are now chains of
  -- extended subtypes in `ext(Γ)`, while the snapshot tables (`Env.SnapshotTable`,
  -- `Value.SnapshotBounds`, Lean-only) relate the rollback views by plain BC subtyping;
  -- needed: the plain decrease `τ ≤ τ'` of a view `τ'` of the sequence from its base `τ`
  -- (fails for `-Exists` steps; alternative: move the snapshot tables to extended subtyping).
  exact sorry

theorem Env.alphaAt_root {Γ : LftCtx} {Ω : Env} {i : Nat} {v : Value}
    (hlook : Ω.lookup i = some v) (P : PathElems) :
    Ω.alphaAt Γ ⟨i, P⟩ = Value.alphaAt Γ ∅ v P := by
  simp only [Env.alphaAt, hlook]

/-- A single source table works for every occurrence of a cyclic mutable borrow,
    and of the reserved borrows and cyclic mutable loans rolled back by the
    snapshot. Its entries at unused identifiers are immaterial. -/
theorem Env.WellFormed.snapshot_table
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {allow : Bool}
    (hΩ : Env.WellFormed D Δ Γ Ω allow) (hΩv : Env.AllValidLifetimes Γ Ω) :
    ∃ bases : SnapTable, Ω.SnapshotTable D Δ Γ bases := by
  classical
  have hD := hΩ.declsWf
  have hwf := hΩ.bindingsWf
  have chooseBase : ∀ ℓ : LoanId, ∃ σ : BC.Value,
      ∀ {π : Path} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v : Value},
        EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) → σ = v.toBC := by
    intro ℓ
    by_cases hex : ∃ π Α_c β τ_p_0 τ_p τ_c_0 τ_c v, EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v)
    · obtain ⟨π, Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, v, hr⟩ := hex
      refine ⟨v.toBC, ?_⟩
      intro π' Α_c' β' τ_p_0' τ_p' τ_c_0' τ_c' v' hr'
      have hπ := hΩ.cmbUnique hr hr'
      subst π'
      have heq := hr.det hr'
      cases heq
      rfl
    · refine ⟨.tuple [], ?_⟩
      intro π Α_c β τ_p_0 τ_p τ_c_0 τ_c v hr
      exact (hex ⟨π, Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, v, hr⟩).elim
  choose base hbase using chooseBase
  have chooseL : ∀ ℓ : LoanId, ∃ e : BC.Value,
      ∀ {π : Path} {vis : Bool} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
        {τs : List BC.Value},
        EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
        BC.SnapErasure D Γ (Ω.alphaAt Γ π) (base ℓ) e ∧
          BC.Subtype D Δ.toBC Γ ∅ e (latestFuture τ_f τs) := by
    intro ℓ
    by_cases hex : ∃ π vis Α_c α τ_f τs, EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
    · obtain ⟨π, vis, Α_c, α, τ_f, τs, hr⟩ := hex
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hc, ht⟩ := hΩ.cmlToCmb hr
      have hv := Env.wellFormed_read_at hwf hr
      have hcw := (Env.wellFormed_read_at hwf hc).2.2.2.1
      have hbw : (base ℓ).WellFormed D Δ.toBC := by
        rw [hbase _ hc]
        exact (hcw.weak hD).toBCWF
      have hle : BC.Subtype D Δ.toBC Γ (Ω.alphaAt Γ π) (base ℓ) (latestFuture τ_f τs) := by
        rw [hbase _ hc]
        -- TODO(exadt-w3): the snapshot base (the retained value's image) must lie below the
        -- latest future view in plain BC subtyping. `Env.WellFormed.cmbContent` (P-SHV) types
        -- the retained value at `τ_f`, but that typing is extended (option (A′)), and plain
        -- subtyping does not follow from extended subtyping.
        exact sorry
      have hcv := (hΩv.read hc).2.2.2.2.2.2
      have hlv := hΩv.read hr
      obtain ⟨e, he, hs⟩ := hle.guidedErasure_self hD hbw
      refine ⟨e, ?_⟩
      intro π' vis' Α_c' α' τ_f' τs' hr'
      have hπ := hΩ.cmlUnique hr hr'
      subst π'
      have heq := hr.det hr'
      cases heq
      exact ⟨he, hs⟩
    · refine ⟨.tuple [], ?_⟩
      intro π vis Α_c α τ_f τs hr
      exact (hex ⟨π, vis, Α_c, α, τ_f, τs, hr⟩).elim
  choose lview hlview using chooseL
  have chooseB : ∀ ℓ : LoanId, ∃ e : BC.Value,
      (∀ {π : Path} {res : Bool} {α₀ α : Lifetime} {p : BC.Value}
        {ts : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Value},
        EnvRead Ω π (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) →
        BC.SnapErasure D Γ (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π)) p e ∧
          BC.Subtype D Δ.toBC Γ ∅ e (latestFuture p ts)) ∧
      (∀ {π : Path} {Α_c : BC.LftSet} {β₀ : Lifetime}
        {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value},
        EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
        BC.SnapErasure D Γ (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π)) p e ∧
          BC.Subtype D Δ.toBC Γ ∅ e (latestFuture p ts)) := by
    intro ℓ
    by_cases hex : ∃ π res α₀ α p ts β₀ β f₀ f,
        EnvRead Ω π (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f)
    · obtain ⟨π, res, α₀, α, p, ts, β₀, β, f₀, f, hr⟩ := hex
      have hv := Env.wellFormed_read_at hwf hr
      have hlv := hΩv.read hr
      obtain ⟨e, he, hs⟩ := (storedView_plain
          (hv.2.2.2.2.1.mem_subtype (latestFuture_mem p ts))).guidedErasure_self
        hD hv.2.2.2.2.2.2.2.1
      refine ⟨e, ?_, ?_⟩
      · intro π' res' α₀' α' p' ts' β₀' β' f₀' f' hr'
        have hπ : π' = π := hΩ.borrowUnique hr hr' rfl rfl
        subst π'
        have heq := hr.det hr'
        cases heq
        exact ⟨he, hs⟩
      · intro π' Α_c' β₀' β' f₀' f' p' ts' hr'
        have hπ : π' = π := hΩ.borrowUnique hr hr' rfl rfl
        subst π'
        have heq := hr.det hr'
        cases heq
    · by_cases hex' : ∃ π Α_c β₀ β f₀ f p ts,
        EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)
      · obtain ⟨π, Α_c, β₀, β, f₀, f, p, ts, hr⟩ := hex'
        have hv := Env.wellFormed_read_at hwf hr
        have hlv := hΩv.read hr
        obtain ⟨e, he, hs⟩ := (storedView_plain
          (hv.2.2.2.2.1.mem_subtype (latestFuture_mem p ts))).guidedErasure_self
          hD hv.2.2.2.2.2.2.1
        refine ⟨e, ?_, ?_⟩
        · intro π' res' α₀' α' p' ts' β₀' β' f₀' f' hr'
          exact (hex ⟨π', res', α₀', α', p', ts', β₀', β', f₀', f', hr'⟩).elim
        · intro π' Α_c' β₀' β' f₀' f' p' ts' hr'
          have hπ : π' = π := hΩ.borrowUnique hr hr' rfl rfl
          subst π'
          have heq := hr.det hr'
          cases heq
          exact ⟨he, hs⟩
      · refine ⟨.tuple [], ?_, ?_⟩
        · intro π' res' α₀' α' p' ts' β₀' β' f₀' f' hr'
          exact (hex ⟨π', res', α₀', α', p', ts', β₀', β', f₀', f', hr'⟩).elim
        · intro π' Α_c' β₀' β' f₀' f' p' ts' hr'
          exact (hex' ⟨π', Α_c', β₀', β', f₀', f', p', ts', hr'⟩).elim
  choose bview hbview using chooseB
  obtain ⟨erase, herase, heraseLe⟩ := BC.SnapErasure.exists_oracle hD Δ.toBC Γ
  obtain ⟨realize, hrealize, hrealizeLe⟩ := Value.exists_realize_oracle hD Δ Γ
  exact ⟨⟨base, bview, lview, Γ, erase, D,
      fun A T n αs τs γs k s => realize A T n αs τs γs k s,
      fun A T n αs τs γs k s => hrealize A T n αs τs γs k s⟩,
    ⟨fun hr => hbase _ hr, fun hr => hlview _ hr,
    fun hr => (hbview _).1 hr, fun hr => (hbview _).2 hr, rfl, herase, heraseLe, rfl,
    fun hT hφ hs hx hle hl₀ hl₁ => hrealizeLe _ _ _ _ _ _ _ _ _ _ hT hφ hs hx hle hl₀ hl₁⟩⟩

/-- The bounds of any source read, at its environment index. -/
theorem Env.WellFormed.snapshot_bounds_read
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {allow : Bool}
    {bases : SnapTable} {π : Path} {c : Value}
    (hΩ : Env.WellFormed D Δ Γ Ω allow) (htable : Ω.SnapshotTable D Δ Γ bases)
    (hr : EnvRead Ω π c) (hlive : c.AllValidLifetimes Γ) (hΩv : Env.AllValidLifetimes Γ Ω) :
    c.SnapshotBounds D Δ Γ (Ω.alphaAt Γ π) bases := by
  have hD := hΩ.declsWf
  obtain ⟨pos, P⟩ := π
  have ha : ∀ Q, Ω.alphaAt Γ ⟨pos, P ++ Q⟩ = Value.alphaAt Γ (Ω.alphaAt Γ ⟨pos, P⟩) c Q :=
    fun _ => Env.alphaAt_append hr
  exact
    { cml := fun Q vis ℓ A α τ_f τs hq => by
        obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c', hc, ht⟩ := hΩ.cmlToCmb (hr.append hq)
        rw [htable.cmb hc]
        obtain ⟨Α, hcw⟩ := hΩ.wellFormed_read hc
        refine ⟨(hcw.2.2.2.1.weak hΩ.declsWf).toBCWF, ?_⟩
        -- TODO(exadt-w3): the snapshot table's `cml` certificate (retained value's image
        -- below `τ_f`, plain BC subtyping): `Env.WellFormed.cmbContent` (P-SHV) types the
        -- retained value at `τ_f`, but that typing is extended (option (A′)).
        exact sorry
      live := hlive
      cmlLive := fun Q vis ℓ A α τ_f τs hq => by
        obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c', hc, -⟩ := hΩ.cmlToCmb (hr.append hq)
        rw [htable.cmb hc]
        obtain ⟨Α, hcw⟩ := hΩ.wellFormed_read hc
        exact toBC_allLive (hcw.2.2.2.1.weak hΩ.declsWf) (hΩv.read hc).2.2.2.2.2.2 rfl
      cmlView := fun hq => by
        have h := htable.cml (hr.append hq)
        rwa [ha] at h
      rb := fun hq => by
        have h := htable.rb (hr.append hq)
        rwa [ha] at h
      crb := fun hq => by
        have h := htable.crb (hr.append hq)
        rwa [ha] at h
      ready := fun hq => (hlive.read hq).2.1
      ctx := htable.ctx
      erase := htable.erase
      eraseLe := htable.eraseLe
      decls := htable.decls
      realizeLe := htable.realizeLe }

/-- The bounds of a root binding, at its top-level index `∅`. -/
theorem Env.WellFormed.snapshot_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {allow : Bool}
    {bases : SnapTable} {i : Nat} {v : Value}
    (hΩ : Env.WellFormed D Δ Γ Ω allow) (htable : Ω.SnapshotTable D Δ Γ bases)
    (hlook : Ω.lookup i = some v) (hlive : v.AllValidLifetimes Γ)
    (hΩv : Env.AllValidLifetimes Γ Ω) :
    v.SnapshotBounds D Δ Γ ∅ bases := by
  have h := hΩ.snapshot_bounds_read htable (EnvRead.base (π := ⟨i, []⟩) hlook (.base rfl rfl))
    hlive hΩv
  rwa [Env.alphaAt_root hlook] at h

theorem Env.WellFormedAndLive.snapshot_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {bases : SnapTable} {i : Nat} {v : Value}
    (hΩ : Env.WellFormedAndLive D Δ Γ Ω) (htable : Ω.SnapshotTable D Δ Γ bases)
    (hlook : Ω.lookup i = some v) :
    v.SnapshotBounds D Δ Γ ∅ bases :=
  hΩ.toWellFormed.snapshot_bounds htable hlook
    (hΩ.allLive_of_envRead (.base (π := ⟨i, []⟩) hlook (.base rfl rfl))) hΩ.allLive

/-- Every source loan's selected payload lies in its own source binding.
    Containment comes from ClosedCycles, not a new guard on refinement. -/
theorem Env.ClosedCycles.snapshot_partners
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {bases : SnapTable} {i : Nat} {v : Value}
    (hclosed : Ω.ClosedCycles)
    (htable : Ω.SnapshotTable D Δ Γ bases)
    (hlook : Ω.lookup i = some v) :
    ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p_0 τ_p τ_c_0 τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧
        bases ℓ = c.toBC := by
  intro P vis ℓ Α_c α τ_f τs hr
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hc, hprefix⟩ :=
    hclosed.1 (EnvRead.base (π := ⟨i, P⟩) hlook hr)
  have hpos : π_b.pos = i := hprefix.1
  have heq := htable.cmb hc
  cases hc with
  | base hlook' hread =>
      rw [hpos, hlook] at hlook'
      cases hlook'
      exact ⟨π_b.projs, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hread, heq⟩

/-- The new retained contract uses the SOURCE payload image, not a circular
    equation with the target image. Local target W is still a separate check. -/
theorem Value.cyclicSnapshot_pairs
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value}
    {bases : SnapTable} (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ Α bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p_0 τ_p τ_c_0 τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) ∧
        bases ℓ = c.toBC)
    (hpairs : CyclicPairs D Δ Γ v) :
    CyclicPairs D Δ Γ (v.cyclicSnapshot bases hidden Α) := by
  have hrel := v.cyclicSnapshot_repr hidden hD hv hb
  constructor
  · intro P vis ℓ A α τ_f τs hr
    obtain ⟨old, hold, hsub⟩ := hrel.read_back hr
    obtain ⟨oldBase, oldSuffix, heq, hbase, hsuffix⟩ := hsub.invert_back
    subst old
    obtain ⟨out, hout, hstar⟩ := hold.cyclicSnapshot bases hidden Α
    rw [Value.cyclicSnapshot] at hstar
    obtain ⟨σs, rfl, -⟩ := hstar.inv_cyclicMutLoan
    have heq := hr.det hout
    cases heq
    obtain ⟨Q, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hc, htable⟩ := hp _ _ _ _ _ _ _ hold
    obtain ⟨cout, hcout, hcstar⟩ := hc.cyclicSnapshot bases hidden Α
    rw [Value.cyclicSnapshot] at hcstar
    have hceq := hcstar.inv_cyclicMutBorrow
    subst hceq
    have hcmb := hv.read_at hc
    have hcw := hcmb.2.2.2.1
    have hbc := (hb.subread hc).subread_at (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)) rfl
    have hrepr := c.cyclicSnapshot_repr true hD hcw hbc
    have hdec := hrepr.toBC_subtype_empty
      (c.cyclicSnapshot_ordinaryBases true hD hcw hbc).1 (hcw.weak hD)
    refine ⟨Q, β, τ_p_0, τ_p, τ_c_0, τ_c, c.cyclicSnapshot bases true A, hcout, ?_, ?_⟩
    · show BC.Compat D τ_c (bases ℓ)
      rw [htable]
      exact (hcmb.2.2.1.wf_compat hD (hcmb.2.2.2.1.weak hD).toBCWF).symm
    · show HasType D Δ Γ ∅ (c.cyclicSnapshot bases true A) (bases ℓ)
      rw [htable]
      exact HasType.of_subtype hdec
  · intro P vis ℓ A β₀ β f ts current hr
    obtain ⟨old, hold, hsub⟩ := hrel.read_back hr
    obtain ⟨c, ts₀, rfl, -, hcurrent⟩ := hsub.invert_back
    obtain ⟨out, hout, hstar⟩ := hold.cyclicSnapshot bases hidden Α
    rw [Value.cyclicSnapshot] at hstar
    obtain ⟨ts', rfl⟩ := hstar.inv_cyclicResLoan
    have heq := hr.det hout
    cases heq
    obtain ⟨Q, b, fb₀, fb, p, tsb, hborrow, ht, hf⟩ := hpairs.2 hold
    obtain ⟨bout, hborrow', hbstar⟩ := hborrow.cyclicSnapshot bases hidden Α
    rw [Value.cyclicSnapshot] at hbstar
    obtain ⟨tsb', rfl, -⟩ := hbstar.inv_cyclicResBorrow
    have hcw := (hv.read_at hold).2.2.2.1
    have hbc := (hb.subread hold).subread_at (Read.cyclicResLoan rfl rfl (.base rfl rfl)) rfl
    have hrepr := c.cyclicSnapshot_repr true hD hcw hbc
    have hdec := hrepr.toBC_subtype_empty
      (c.cyclicSnapshot_ordinaryBases true hD hcw hbc).1 (hcw.weak hD)
    exact ⟨Q, b, fb₀, fb, p, _, hborrow',
      Value.CompatTransport.of_subtypeBack hD (hcw.weak hD) hdec ht, hf.1,
      HasType.ofSubtypeBack_at hdec hrepr.hiddenOf_eq.ge hf.2⟩

end BorrowCheck.LLBCA

end

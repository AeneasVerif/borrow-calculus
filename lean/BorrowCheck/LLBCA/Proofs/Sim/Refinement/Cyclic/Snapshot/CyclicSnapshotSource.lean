module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotLocal
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The source facts about one snapshot table: `base ℓ` is the payload image of
    the cyclic mutable borrow `ℓ`, and the rollback views are erasures, at the
    sequence's own environment index, lying below the latest future at `∅`. -/
structure Env.SnapshotTable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LLBCA.LftCtx) (Ω : Env)
    (bases : SnapTable) : Prop where
  cmb : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c : Value},
    EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) → bases ℓ = c.toBC
  cml : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    BC.SnapErasure D Γ (Ω.alphaAt Γ π) (bases ℓ) (bases.lview ℓ) ∧
      SubtypeGhost D Δ Γ ∅ (bases.lview ℓ) (latestFuture τ_f τs)
  rb : ∀ {π : Path} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Value}
    {ts : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Value},
    EnvRead Ω π (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) →
    BC.SnapErasure D Γ (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π)) p
        (bases.bview ℓ) ∧
      SubtypeGhost D Δ Γ ∅ (bases.bview ℓ) (latestFuture p ts)
  crb : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value},
    EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
    BC.SnapErasure D Γ (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π)) p
        (bases.bview ℓ) ∧
      SubtypeGhost D Δ Γ ∅ (bases.bview ℓ) (latestFuture p ts)
  ctx : bases.ctx = Γ
  erase : ∀ F x y, BC.SnapErasure D Γ F x (bases.erase F x y)
  eraseLe : ∀ F x y, SubtypeMixed D Δ Γ Γ.ghosts .circ F x y → x.WellFormedL D Δ.toBC →
    x.Closed →
    SubtypeGhost D Δ Γ ∅ (bases.erase F x y) y
  decls : bases.decls = D
  realizeLe : ∀ {A : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {k : Nat} {s : Value}
    {φ : BC.Value}, D.HasTypeDecl T T_d → (T_d.fieldTypes n αs τs)[k]? = some φ →
    s.WellFormed D Δ Γ A true → s.Exposed → SubtypeMixed D Δ Γ Γ.ghosts .circ A s.toBC φ →
    s.toBC.LCv [] → φ.LCv [] →
    SubtypeGhost D Δ Γ ∅ (bases.realize A T n αs τs k s).toBC φ ∧
      (bases.realize A T n αs τs k s).WellFormed D Δ Γ A true
  /-- The `±Γ` residuals of the rollback views and of the oracles. -/
  cmlPm : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (bases.lview ℓ) (latestFuture τ_f τs)
  rbPm : ∀ {π : Path} {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {p : BC.Value}
    {ts : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Value},
    EnvRead Ω π (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) →
    SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (bases.bview ℓ) (latestFuture p ts)
  crbPm : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value},
    EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
    SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (bases.bview ℓ) (latestFuture p ts)
  eraseLePm : ∀ F x y, SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) F x y →
    x.WellFormedL D Δ.toBC → x.Closed →
    SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (bases.erase F x y) y
  realizeLePm : ∀ {A : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {k : Nat} {s : Value}
    {φ : BC.Value}, D.HasTypeDecl T T_d → (T_d.fieldTypes n αs τs)[k]? = some φ →
    s.WellFormed D Δ Γ A true → s.Exposed → SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) A s.toBC φ →
    SubtypeGhostPol D Δ Γ (.pm Γ) ∅ (bases.realize A T n αs τs k s).toBC φ

instance : CoeFun (Env.SnapshotTable D Δ Γ Ω bases)
    (fun _ => ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) → bases ℓ = c.toBC) :=
  ⟨Env.SnapshotTable.cmb⟩

theorem Env.alphaAt_root {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v : Value}
    (hlook : Ω.lookup i = some v) (P : PathElems) :
    Ω.alphaAt Γ ⟨i, P⟩ = Value.alphaAt Γ ∅ v P := by
  simp only [Env.alphaAt, hlook]

/-- A single source table works for every occurrence of a cyclic mutable borrow,
    and of the reserved borrows and cyclic mutable loans rolled back by the
    snapshot. Its entries at unused identifiers are immaterial. -/
theorem Env.WellFormed.snapshot_table
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env} {allow : Bool}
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
          SubtypeGhost D Δ Γ ∅ e (latestFuture τ_f τs) ∧
          SubtypeGhostPol D Δ Γ (.pm Γ) ∅ e (latestFuture τ_f τs) := by
    intro ℓ
    by_cases hex : ∃ π vis Α_c α τ_f τs, EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
    · obtain ⟨π, vis, Α_c, α, τ_f, τs, hr⟩ := hex
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hc, ht⟩ := hΩ.cmlToCmb hr
      have hv := Env.wellFormed_read_at hwf hr
      have hcw := (Env.wellFormed_read_at hwf hc).2.2.2.1
      have hbw : (base ℓ).WellFormedL D Δ.toBC := by
        rw [hbase _ hc]
        exact hcw.toBC
      have hle : SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) (Ω.alphaAt Γ π) (base ℓ)
          (latestFuture τ_f τs) := by
        rw [hbase _ hc]
        exact (SubtypeMixed.of_empty_alpha_pol ht).transRule
          (hv.2.2.1.mem_subtypePm (latestFuture_mem τ_f τs))
      obtain ⟨e, he, hs⟩ := hle.erasure_pullbackRecPol hD (BC.PullPol.pm Γ) hbw
        (by rw [hbase _ hc]; exact (hcw.weak hD).toBC_closed)
        (fun a ha => Or.inl (BC.SnapErasure.subsumed_self a ha)) .refl
      refine ⟨e, ?_⟩
      intro π' vis' Α_c' α' τ_f' τs' hr'
      have hπ := hΩ.cmlUnique hr hr'
      subst π'
      have heq := hr.det hr'
      cases heq
      exact ⟨he, hs.pkill, hs⟩
    · refine ⟨.tuple [], ?_⟩
      intro π vis Α_c α τ_f τs hr
      exact (hex ⟨π, vis, Α_c, α, τ_f, τs, hr⟩).elim
  choose lview hlview using chooseL
  have chooseB : ∀ ℓ : LoanId, ∃ e : BC.Value,
      (∀ {π : Path} {res : Bool} {α₀ α : Lifetime} {p : BC.Value}
        {ts : List BC.Value} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f : BC.Value},
        EnvRead Ω π (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) →
        BC.SnapErasure D Γ (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π)) p e ∧
          SubtypeGhost D Δ Γ ∅ e (latestFuture p ts) ∧
          SubtypeGhostPol D Δ Γ (.pm Γ) ∅ e (latestFuture p ts)) ∧
      (∀ {π : Path} {Α_c : BC.LftSet} {β₀ : Lifetime}
        {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value},
        EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
        BC.SnapErasure D Γ (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π)) p e ∧
          SubtypeGhost D Δ Γ ∅ e (latestFuture p ts) ∧
          SubtypeGhostPol D Δ Γ (.pm Γ) ∅ e (latestFuture p ts)) := by
    intro ℓ
    by_cases hex : ∃ π res α₀ α p ts β₀ β f₀ f,
        EnvRead Ω π (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f)
    · obtain ⟨π, res, α₀, α, p, ts, β₀, β, f₀, f, hr⟩ := hex
      have hv := Env.wellFormed_read_at hwf hr
      have hlv := hΩv.read hr
      obtain ⟨e, he, hs⟩ := (hv.2.2.2.2.1.mem_subtypePm (latestFuture_mem p ts)).erasure_pullbackRecPol
        hD (BC.PullPol.pm Γ) hv.2.2.2.2.2.2.2.1.toL (BC.Value.WellFormed.closed _ hv.2.2.2.2.2.2.2.1)
        (fun a ha => Or.inl (BC.SnapErasure.subsumed_self a ha)) .refl
      refine ⟨e, ?_, ?_⟩
      · intro π' res' α₀' α' p' ts' β₀' β' f₀' f' hr'
        have hπ : π' = π := hΩ.borrowUnique hr hr' rfl rfl
        subst π'
        have heq := hr.det hr'
        cases heq
        exact ⟨he, hs.pkill, hs⟩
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
        obtain ⟨e, he, hs⟩ := (hv.2.2.2.2.1.mem_subtypePm (latestFuture_mem p ts)).erasure_pullbackRecPol
          hD (BC.PullPol.pm Γ) hv.2.2.2.2.2.2.1.toL (BC.Value.WellFormed.closed _ hv.2.2.2.2.2.2.1)
          (fun a ha => Or.inl (BC.SnapErasure.subsumed_self a ha)) .refl
        refine ⟨e, ?_, ?_⟩
        · intro π' res' α₀' α' p' ts' β₀' β' f₀' f' hr'
          exact (hex ⟨π', res', α₀', α', p', ts', β₀', β', f₀', f', hr'⟩).elim
        · intro π' Α_c' β₀' β' f₀' f' p' ts' hr'
          have hπ : π' = π := hΩ.borrowUnique hr hr' rfl rfl
          subst π'
          have heq := hr.det hr'
          cases heq
          exact ⟨he, hs.pkill, hs⟩
      · refine ⟨.tuple [], ?_, ?_⟩
        · intro π' res' α₀' α' p' ts' β₀' β' f₀' f' hr'
          exact (hex ⟨π', res', α₀', α', p', ts', β₀', β', f₀', f', hr'⟩).elim
        · intro π' Α_c' β₀' β' f₀' f' p' ts' hr'
          exact (hex' ⟨π', Α_c', β₀', β', f₀', f', p', ts', hr'⟩).elim
  choose bview hbview using chooseB
  obtain ⟨erase, herase, heraseLe, heraseLePm⟩ := SubtypeMixed.exists_snapErasure_oraclePm hD Δ Γ
  obtain ⟨realize, hrealize, hrealizeLe, hrealizeLePm⟩ := Value.exists_realize_oraclePm hD Δ Γ
  exact ⟨⟨base, bview, lview, Γ, erase, D,
      fun A T n αs τs k s => realize A T n αs τs k s,
      fun A T n αs τs k s => hrealize A T n αs τs k s⟩,
    ⟨fun hr => hbase _ hr, fun hr => ⟨(hlview _ hr).1, (hlview _ hr).2.1⟩,
    fun hr => ⟨((hbview _).1 hr).1, ((hbview _).1 hr).2.1⟩,
    fun hr => ⟨((hbview _).2 hr).1, ((hbview _).2 hr).2.1⟩, rfl, herase, heraseLe, rfl,
    fun hT hφ hs hx hle hl₀ hl₁ => hrealizeLe _ _ _ _ _ _ _ _ _ hT hφ hs hx hle hl₀ hl₁,
    fun hr => (hlview _ hr).2.2, fun hr => ((hbview _).1 hr).2.2,
    fun hr => ((hbview _).2 hr).2.2, heraseLePm,
    fun hT hφ hs hx hle => hrealizeLePm _ _ _ _ _ _ _ _ _ hT hφ hs hx hle⟩⟩

/-- The bounds of any source read, at its environment index. -/
theorem Env.WellFormed.snapshot_bounds_read
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env} {allow : Bool}
    {bases : SnapTable} {π : Path} {c : Value}
    (hΩ : Env.WellFormed D Δ Γ Ω allow) (htable : Ω.SnapshotTable D Δ Γ bases)
    (hr : EnvRead Ω π c) (hlive : c.AllValidLifetimes Γ) (hΩv : Env.AllValidLifetimes Γ Ω) :
    c.SnapshotBounds D Δ Γ (Ω.alphaAt Γ π) bases := by
  obtain ⟨pos, P⟩ := π
  have ha : ∀ Q, Ω.alphaAt Γ ⟨pos, P ++ Q⟩ = Value.alphaAt Γ (Ω.alphaAt Γ ⟨pos, P⟩) c Q :=
    fun _ => Env.alphaAt_append hr
  exact
    { cml := fun Q vis ℓ A α τ_f τs hq => by
        obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c', hc, ht⟩ := hΩ.cmlToCmb (hr.append hq)
        rw [htable.cmb hc]
        obtain ⟨Α, hcw⟩ := hΩ.wellFormed_read hc
        exact ⟨hcw.2.2.2.1.toBC, ht.pkill⟩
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
      realizeLe := htable.realizeLe
      cmlPm := fun hq => by
        obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c', hc, ht⟩ := hΩ.cmlToCmb (hr.append hq)
        rw [htable.cmb hc]
        exact ht
      cmlViewPm := fun hq => htable.cmlPm (hr.append hq)
      rbPm := fun hq => htable.rbPm (hr.append hq)
      crbPm := fun hq => htable.crbPm (hr.append hq)
      eraseLePm := htable.eraseLePm
      realizeLePm := htable.realizeLePm }

/-- The bounds of a root binding, at its top-level index `∅`. -/
theorem Env.WellFormed.snapshot_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env} {allow : Bool}
    {bases : SnapTable} {i : Nat} {v : Value}
    (hΩ : Env.WellFormed D Δ Γ Ω allow) (htable : Ω.SnapshotTable D Δ Γ bases)
    (hlook : Ω.lookup i = some v) (hlive : v.AllValidLifetimes Γ)
    (hΩv : Env.AllValidLifetimes Γ Ω) :
    v.SnapshotBounds D Δ Γ ∅ bases := by
  have h := hΩ.snapshot_bounds_read htable (EnvRead.base (π := ⟨i, []⟩) hlook (.base rfl rfl))
    hlive hΩv
  rwa [Env.alphaAt_root hlook] at h

theorem Env.WellFormedAndLive.snapshot_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {bases : SnapTable} {i : Nat} {v : Value}
    (hΩ : Env.WellFormedAndLive D Δ Γ Ω) (htable : Ω.SnapshotTable D Δ Γ bases)
    (hlook : Ω.lookup i = some v) :
    v.SnapshotBounds D Δ Γ ∅ bases :=
  hΩ.toWellFormed.snapshot_bounds htable hlook
    (hΩ.allLive_of_envRead (.base (π := ⟨i, []⟩) hlook (.base rfl rfl))) hΩ.allLive

/-- Every source loan's selected payload lies in its own source binding.
    Containment comes from ClosedCycles, not a new guard on refinement. -/
theorem Env.ClosedCycles.snapshot_partners
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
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
    have hcw := (hv.read_at hc).2.2.2.1
    have hpayloadBounds := (hb.subread hc).subread_at
      (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)) rfl
    have hpayloadRepr := c.cyclicSnapshot_repr true hD hcw hpayloadBounds
    refine ⟨Q, β, τ_p_0, τ_p, τ_c_0, τ_c, c.cyclicSnapshot bases true A, hcout, ?_⟩
    show HasTypeGhostPol D Δ Γ (.pm Γ) ∅ _ (bases ℓ)
    rw [htable]
    exact hpayloadRepr.toBC_link (.refl _) (.refl _) subset_rfl
      (c.cyclicSnapshot_ordinaryBases true hD hcw hpayloadBounds).2.2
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
    have hdec := (c.cyclicSnapshot_repr true hD hcw hbc).toBC_link (Α := ∅)
      (.refl _) (.refl _) subset_rfl
      (c.cyclicSnapshot_ordinaryBases true hD hcw hbc).2.2
    exact ⟨Q, b, fb₀, fb, p, _, hborrow', .transRule hdec ht, hf⟩

end BorrowCheck.LLBCA

end

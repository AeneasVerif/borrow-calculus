module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ResDesc515
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FilterKill575

/-!
# RES-DESC with the filter tracking (round m584A)

`reports/bc3-wA-m584.md`. RES-DESC (`Value.resDesc_m515I`) descends a content typing along a loan
spine through live reservations, but its reached outcome does not record the filters of the crossed
nodes (m575A's `BC.Ty.SrcFilt_m575A` is a BC-path notion; `BC.Ty.LoanAtFP` has no reserved-loan
step). HIDE-NORM's content retarget (`FoldPassHideNorm580.lean`) needs them at the reservation twin
of (L5), `Env.ActResHbvNF_m582A`. This file states them at the LLBCα level:

* `Value.SrcFiltV_m584A Γ τ v P Α'` — every mutable borrow (view `α`) crossed by `deref` and every live
  reservation (BC region `a`) crossed by `.loan` on `P` filters the reached index: each member of
  `Α'` is below the crossed region or below a lifetime of `τ` (`BC.LftSet.ArlBound Γ {·} τ Α'`);
* `Value.CrossV_m584A Γ γ v P` — `γ` is below every such crossed region;
  `Value.SrcFiltV_m584A.crossV` derives it for a live member-witness below no lifetime of `τ`;
* **`Value.resDescF_m584A`** — RES-DESC with the reached outcome carrying `Value.SrcFiltV_m584A`
  (`Value.ResDescOutF_m584A`): the `SLPathFP` layer by m575A's `BC.SubtypeTF.fieldDescTrF_m575A`
  (`Value.SLPathFP.descLayerF_m584A`), the crossed reservation through the X1 recursion at
  `filterLe a Α₁` (`Value.SrcFiltV_m584A.throughRes`).

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### The value-level filter tracking -/

/-- Proof-only (round m584A): **every crossed mutable borrow and live reservation filters the
    reached index** — for each mutable borrow (view `α`) read at a prefix `S₁` of `P` entered by
    `deref`, and each live reservation (BC region `a`) read at a prefix `S₁` entered by `.loan`,
    every member of `Α'` is below that region or below a lifetime of `τ`. -/
def Value.SrcFiltV_m584A (Γ : BC.LftCtx) (τ : BC.Ty) (v : Value) (P : PathElems)
    (Α' : BC.LftSet) : Prop :=
  (∀ (S₁ S₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ₀ τ' : BC.Ty)
      (w : Value), P = S₁ ++ .deref :: S₂ → Read v S₁ (.mutBorrow ℓ α₀ α τ₀ τ' w) →
      BC.LftSet.ArlBound Γ {α} τ Α') ∧
  ∀ (S₁ S₂ : PathElems) (ℓ : LoanId) (a₀ : Lifetime) (a : Option Lifetime) (σ_p : BC.Ty)
      (w : Value) (vis : Bool) (b₀ : Lifetime) (b : Option Lifetime) (σ_f : BC.Ty)
      (σs : List BC.Ty), P = S₁ ++ .loan :: S₂ →
      Read v S₁ (.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs) → BC.LftSet.ArlBound Γ {a} τ Α'

/-- Proof-only (round m584A): **`γ` is below every crossed mutable borrow's view and every crossed
    live reservation's region** on `P`. -/
def Value.CrossV_m584A (Γ : BC.LftCtx) (γ : Lifetime) (v : Value) (P : PathElems) : Prop :=
  (∀ (S₁ S₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ₀ τ' : BC.Ty)
      (w : Value), P = S₁ ++ .deref :: S₂ → Read v S₁ (.mutBorrow ℓ α₀ α τ₀ τ' w) →
      BC.LftLe Γ (some γ) α) ∧
  ∀ (S₁ S₂ : PathElems) (ℓ : LoanId) (a₀ : Lifetime) (a : Option Lifetime) (σ_p : BC.Ty)
      (w : Value) (vis : Bool) (b₀ : Lifetime) (b : Option Lifetime) (σ_f : BC.Ty)
      (σs : List BC.Ty), P = S₁ ++ .loan :: S₂ →
      Read v S₁ (.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs) → BC.LftLe Γ (some γ) a

/-- **An `SLPathFP` path crosses no live reservation.** -/
theorem Value.SLPathFP.noRes_m584A {v : Value} {P : PathElems} {P' : BC.PathElems}
    (h : v.SLPathFP P P') :
    ∀ {S₁ S₂ : PathElems} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {σ_p : BC.Ty}
      {w : Value} {vis : Bool} {b₀ : Lifetime} {b : Option Lifetime} {σ_f : BC.Ty}
      {σs : List BC.Ty}, P = S₁ ++ .loan :: S₂ →
      ¬ Read v S₁ (.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs) := by
  induction h with
  | nil =>
      intro S₁ S₂ _ _ _ _ _ _ _ _ _ _ hP
      cases S₁ with
      | nil => cases hP
      | cons _ _ => cases hP
  | box _ ih | mutBorrow _ ih | fakeMutLoan _ ih | shrLoanVis _ ih | shrLoanHid _ ih
  | iteT _ ih | iteF _ ih =>
      intro S₁ S₂ _ _ _ _ _ _ _ _ _ _ hP hr
      cases S₁ with
      | nil => cases hr.det (.base rfl rfl)
      | cons e S₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hP hr'
  | tuple hget _ ih | adt hget _ ih | variants _ hget _ ih =>
      intro S₁ S₂ _ _ _ _ _ _ _ _ _ _ hP hr
      cases S₁ with
      | nil => cases hr.det (.base rfl rfl)
      | cons e S₁ =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, hget, Option.some.injEq] at hc
          subst hc
          exact ih hP hr'

namespace Value.SrcFiltV_m584A

variable {Γ : BC.LftCtx}

/-- A larger target. -/
theorem mono {τ τ₀ : BC.Ty} {v : Value} {P : PathElems} {Α' : BC.LftSet}
    (h : Value.SrcFiltV_m584A Γ τ₀ v P Α') (hs : τ₀.lifetimes ⊆ τ.lifetimes) :
    Value.SrcFiltV_m584A Γ τ v P Α' :=
  ⟨fun S₁ S₂ ℓ α₀ α τ₀' τ' w hS hr => (h.1 S₁ S₂ ℓ α₀ α τ₀' τ' w hS hr).mono hs,
    fun S₁ S₂ ℓ a₀ a σ_p w vis b₀ b σ_f σs hS hr =>
      (h.2 S₁ S₂ ℓ a₀ a σ_p w vis b₀ b σ_f σs hS hr).mono hs⟩

/-- A further bounded index (target peels, a filter). -/
theorem trans {τ τ₁ : BC.Ty} {v : Value} {P : PathElems} {Α' Α'' : BC.LftSet}
    (h : Value.SrcFiltV_m584A Γ τ v P Α') (hB : BC.LftSet.ArlBound Γ Α' τ₁ Α'')
    (hs : τ₁.lifetimes ⊆ τ.lifetimes) : Value.SrcFiltV_m584A Γ τ v P Α'' :=
  ⟨fun S₁ S₂ ℓ α₀ α τ₀' τ' w hS hr => (h.1 S₁ S₂ ℓ α₀ α τ₀' τ' w hS hr).trans hB hs,
    fun S₁ S₂ ℓ a₀ a σ_p w vis b₀ b σ_f σs hS hr =>
      (h.2 S₁ S₂ ℓ a₀ a σ_p w vis b₀ b σ_f σs hS hr).trans hB hs⟩

/-- **On an `SLPathFP` path, m575A's BC filter tracking is the value-level one.** -/
theorem ofSL {τ : BC.Ty} {v : Value} {P : PathElems} {P' : BC.PathElems} {Α' : BC.LftSet}
    (hs : v.SLPathFP P P') (hF : BC.Ty.SrcFilt_m575A Γ τ v.toBC P' Α') :
    Value.SrcFiltV_m584A Γ τ v P Α' :=
  ⟨fun _ _ _ _ α _ _ _ hS hr => by
      obtain ⟨S₁', S₂', hS', hn⟩ := hs.mbCross_m575A hS hr
      exact hF S₁' S₂' α _ _ hS' hn,
    fun _ _ _ _ _ _ _ _ _ _ _ _ hS hr => (hs.noRes_m584A hS hr).elim⟩

/-- **Through a live reservation** (the X1 recursion of RES-DESC): the top `SLPathFP` segment `R₁`
    tracked at `X = filterLe a Α₁` (every member below the reservation's region `a`), the current's
    segment `R₂` tracked at the reached `Α₂`, which `X` bounds. -/
theorem throughRes {τ : BC.Ty} {v : Value} {R₁ R₂ : PathElems} {R₁' : BC.PathElems}
    {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {σ_p : BC.Ty} {w : Value} {vis : Bool}
    {b₀ : Lifetime} {b : Option Lifetime} {σ_f : BC.Ty} {σs : List BC.Ty} {X Α₂ : BC.LftSet}
    (hs₁ : v.SLPathFP R₁ R₁')
    (hru : Read v R₁ (.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs))
    (hF₁ : Value.SrcFiltV_m584A Γ τ v R₁ X) (hX : ∀ x ∈ X, BC.LftLe Γ x a)
    (hF₂ : Value.SrcFiltV_m584A Γ τ w R₂ Α₂) (hB₂ : BC.LftSet.ArlBound Γ X τ Α₂) :
    Value.SrcFiltV_m584A Γ τ v (R₁ ++ .loan :: R₂) Α₂ := by
  have hXa : BC.LftSet.ArlBound Γ {a} τ X := fun x hx =>
    ⟨a, hX x hx, .inl (Finset.mem_singleton_self a)⟩
  refine ⟨fun S₁ S₂ ℓ' α₀' α' τ₀' τ' w' hS hr => ?_,
    fun S₁ S₂ ℓ' a₀' a' σ_p' w' vis' b₀' b' σ_f' σs' hS hr => ?_⟩
  · rcases List.append_eq_append_iff.mp hS with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
    · cases c with
      | nil => simp at hc
      | cons e c =>
          simp only [List.cons_append, List.cons.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          exact hF₂.1 c S₂ ℓ' α₀' α' τ₀' τ' w' rfl (Read.splitRes_m515I hru hr)
    · cases c with
      | nil => simp at hc
      | cons e c =>
          simp only [List.cons_append, List.cons.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          exact (hF₁.1 S₁ c ℓ' α₀' α' τ₀' τ' w' rfl hr).trans hB₂ subset_rfl
  · rcases List.append_eq_append_iff.mp hS with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
    · cases c with
      | nil =>
          simp only [List.append_nil] at hr
          cases Read.det hr hru
          exact hXa.trans hB₂ subset_rfl
      | cons e c =>
          simp only [List.cons_append, List.cons.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          exact hF₂.2 c S₂ ℓ' a₀' a' σ_p' w' vis' b₀' b' σ_f' σs' rfl (Read.splitRes_m515I hru hr)
    · cases c with
      | nil =>
          simp only [List.append_nil] at hru
          cases Read.det hr hru
          exact hXa.trans hB₂ subset_rfl
      | cons e c =>
          simp only [List.cons_append, List.cons.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          exact (hs₁.noRes_m584A rfl hr).elim

/-- **A live member-witness below no lifetime of the target is below every crossed region.** -/
theorem crossV {τ : BC.Ty} {v : Value} {P : PathElems} {Α' : BC.LftSet}
    (h : Value.SrcFiltV_m584A Γ τ v P Α') {γ : Lifetime} (hγl : γ ∈ Γ.live) {b : Option Lifetime}
    (hb : b ∈ Α') (hγb : BC.LftLe Γ (some γ) b)
    (hτ : ∀ l ∈ τ.lifetimes, ¬ BC.LftLe Γ (some γ) (some l)) : Value.CrossV_m584A Γ γ v P := by
  have key : ∀ c : Option Lifetime, BC.LftSet.ArlBound Γ {c} τ Α' → BC.LftLe Γ (some γ) c :=
    fun c hc => by
      obtain ⟨δ, hbδ, hδ⟩ := hc b hb
      rcases hδ with hδ | hδ
      · rw [Finset.mem_singleton] at hδ
        subst hδ
        exact hγb.trans hbδ
      · cases δ with
        | none =>
            exact (BC.LftLiveOpt.not_le_none (show BC.LftLiveOpt Γ (some γ) from hγl)
              (hγb.trans hbδ)).elim
        | some z => exact (hτ z (hδ z rfl) (hγb.trans hbδ)).elim
  exact ⟨fun S₁ S₂ ℓ α₀ α τ₀ τ' w hS hr => key α (h.1 S₁ S₂ ℓ α₀ α τ₀ τ' w hS hr),
    fun S₁ S₂ ℓ a₀ a σ_p w vis b₀ b σ_f σs hS hr =>
      key a (h.2 S₁ S₂ ℓ a₀ a σ_p w vis b₀ b σ_f σs hS hr)⟩

end Value.SrcFiltV_m584A

/-! ### RES-DESC with the filter tracking -/

/-- Proof-only (round m584A): **`Value.ResDescOut_m515I` with the reached outcome filter-tracked**
    (`Value.SrcFiltV_m584A`); the node-judgement and X2 outcomes are unchanged. -/
def Value.ResDescOutF_m584A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (v : Value) (τ : BC.Ty) (P : PathElems) : Prop :=
  (∃ (N : Value) (t : BC.Ty) (Α' : BC.LftSet), Read v P N ∧ BC.SubtypeTF D Δ Γ Α' N.toBC t ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧ t.lifetimes ⊆ τ.lifetimes ∧
    BC.LftSet.ArlBound Γ Α τ Α' ∧ Value.SrcFiltV_m584A Γ τ v P Α' ∧
    ∀ N' v', Write v P N' v' → BC.SubtypeTF D Δ Γ Α' N'.toBC t → BC.SubtypeTF D Δ Γ Α v'.toBC τ) ∨
  (∃ (P₁ P₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet), P = P₁ ++ P₂ ∧
    Read v P₁ N ∧ BC.SubtypeTF.ArlPreJ D Δ Γ Α' N.toBC t ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧ t.lifetimes ⊆ τ.lifetimes ∧
    BC.LftSet.ArlBound Γ Α τ Α' ∧
    ∀ N' v', Write v P₁ N' v' → BC.SubtypeTF D Δ Γ Α' N'.toBC t →
      BC.SubtypeTF D Δ Γ Α v'.toBC τ) ∨
  (∃ (P₁ P₂ : PathElems) (ℓ : LoanId) (a₀ : Lifetime) (a : Option Lifetime) (σ_p : BC.Ty)
      (w : Value) (vis : Bool) (b₀ : Lifetime) (b : Option Lifetime) (σ_f : BC.Ty)
      (σs : List BC.Ty) (t : BC.Ty) (Α' : BC.LftSet),
    P = P₁ ++ .loan :: P₂ ∧ Read v P₁ (.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs) ∧
    BC.ResX2_m515I D Δ Γ a σ_p w.toBC b (latestFuture σ_f σs) Α' t ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧ t.lifetimes ⊆ τ.lifetimes ∧
    BC.LftSet.ArlBound Γ Α τ Α' ∧
    ∀ N' v', Write v P₁ N' v' → BC.SubtypeTF D Δ Γ Α' N'.toBC t →
      BC.SubtypeTF D Δ Γ Α v'.toBC τ)

section ResDescF

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- **The `SLPathFP` layer with the filter tracking** (`Value.SLPathFP.descLayer_m515I` on m575A's
    `BC.SubtypeTF.fieldDescTrF_m575A`). -/
theorem Value.SLPathFP.descLayerF_m584A {v u : Value} {P : PathElems} {P' : BC.PathElems}
    {Α : BC.LftSet} {τ : BC.Ty} (hD : D.WellFormed) (hs : v.SLPathFP P P') (hru : Read v P u)
    (hwf : v.toBC.WellFormed D Δ) (h : BC.SubtypeTF D Δ Γ Α v.toBC τ) :
    (∃ (t : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF D Δ Γ Α' u.toBC t ∧
      BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧ t.lifetimes ⊆ τ.lifetimes ∧
      BC.LftSet.ArlBound Γ Α τ Α' ∧ Value.SrcFiltV_m584A Γ τ v P Α' ∧
      ∀ N' v', Write v P N' v' → BC.SubtypeTF D Δ Γ Α' N'.toBC t →
        BC.SubtypeTF D Δ Γ Α v'.toBC τ) ∨
    (∃ (P₁ P₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet), P = P₁ ++ P₂ ∧
      Read v P₁ N ∧ BC.SubtypeTF.ArlPreJ D Δ Γ Α' N.toBC t ∧
      BC.SubtypeTF.DescTgt_m186B D Δ τ t ∧ t.lifetimes ⊆ τ.lifetimes ∧
      BC.LftSet.ArlBound Γ Α τ Α' ∧
      ∀ N' v', Write v P₁ N' v' → BC.SubtypeTF D Δ Γ Α' N'.toBC t →
        BC.SubtypeTF D Δ Γ Α v'.toBC τ) := by
  rcases BC.SubtypeTF.fieldDescTrF_m575A hD _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _)
      (hs.read_toBC hru) hwf h with ⟨t, Α', hst, htg, hT, hB, -, hF, hr⟩ |
    ⟨P₁', P₂', u₁, t, Α', hP, hst, hj, htg, hT, hB, -, hr⟩
  · exact .inl ⟨t, Α', hst, htg, hT.lifetimes_subset, hB, Value.SrcFiltV_m584A.ofSL hs hF,
      fun N' v' hw hN' => hr N'.toBC v'.toBC (hs.write_toBC hru hw) hN'⟩
  · obtain ⟨R₁, R₂, rfl, hs₁, -⟩ := hs.split_fwv hP hst
    obtain ⟨N, hrN, -⟩ := hru.split
    have hNu : N.toBC = u₁ := BC.Ty.LoanAtFP.det_fwv (hs₁.read_toBC hrN) hst
    subst hNu
    exact .inr ⟨R₁, R₂, N, t, Α', rfl, hrN, hj, htg, hT.lifetimes_subset, hB,
      fun N' v' hw hN' => hr N'.toBC v'.toBC (hs₁.write_toBC hrN hw) hN'⟩

/-- **RES-DESC with the filter tracking** (round m584A; `Value.resDesc_m515I`'s induction, the
    reached outcome tracked: the `SLPathFP` layer by `Value.SLPathFP.descLayerF_m584A`, the crossed
    reservation by `Value.SrcFiltV_m584A.throughRes` — its current is descended at `filterLe a Α₁`,
    whose members are below the reservation's region). Round m639A: the value's sets of variants
    are guarded (SPLIT-RES's hypothesis). -/
theorem Value.resDescF_m584A (hD : D.WellFormed) :
    ∀ (n : Nat) (P : PathElems), P.length < n → ∀ (v M : Value) (Α : BC.LftSet) (τ : BC.Ty),
      v.LoanSpineAlong false P → v.VariantsGuarded_m637 → Read v P M → v.toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ Α v.toBC τ → Value.ResDescOutF_m584A D Δ Γ Α v τ P := by
  intro n
  induction n with
  | zero => intro P hP; exact absurd hP (Nat.not_lt_zero _)
  | succ n ih =>
  intro P hPn v M Α τ hls hg hrM hwf h
  rcases Value.LoanSpineAlong.splitRes_m515I P v hls hg with ⟨P', hs⟩ | ⟨R₁, R₂, R₁', ℓ, a₀, a, σ_p, w,
      vis, b₀, b, σ_f, σs, rfl, hs₁, hru, hlw⟩
  · rcases hs.descLayerF_m584A hD hrM hwf h with ⟨t, Α', hst, htg, hT, hB, hF, hr⟩ |
      ⟨P₁, P₂, N, t, Α', hP, hrN, hj, htg, hT, hB, hr⟩
    · exact .inl ⟨M, t, Α', hrM, hst, htg, hT, hB, hF, hr⟩
    · exact .inr (.inl ⟨P₁, P₂, N, t, Α', hP, hrN, hj, htg, hT, hB, hr⟩)
  · rcases hs₁.descLayerF_m584A hD hru hwf h with ⟨t, Α', hst, htg, hT, hB, hF₁, hr⟩ |
      ⟨P₁, P₂, N, t, Α', hP, hrN, hj, htg, hT, hB, hr⟩
    · rw [Value.toBC_resLoanTrue_m515I] at hst
      have hwu : (BC.Ty.resLoan (BC.LftVar.ofOpt a) σ_p w.toBC (BC.LftVar.ofOpt b)
          (latestFuture σ_f σs)).WellFormed D Δ := by
        rw [← Value.toBC_resLoanTrue_m515I ℓ a₀ a σ_p w vis b₀ b σ_f σs]
        exact (hs₁.read_toBC hru).wellFormed hwf
      obtain ⟨-, -, hwp, hwc, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwu
      obtain ⟨Α₁, t₁, hpeel, hl₁, hB₁, hdt₁, hout⟩ :=
        BC.SubtypeTF.resHeadTr_m515I hwp _ Α' t (Nat.lt_succ_self _) hst
      have hreb₁ : ∀ N' v', Write v R₁ N' v' → BC.SubtypeTF D Δ Γ Α₁ N'.toBC t₁ →
          BC.SubtypeTF D Δ Γ Α v'.toBC τ := fun N' v' hw hN' => hr N' v' hw (hpeel _ hN')
      have hτ₁ : t₁.lifetimes ⊆ τ.lifetimes := hl₁.trans hT
      have hB₁' : BC.LftSet.ArlBound Γ Α τ Α₁ := BC.LftSet.ArlBound.trans hB hB₁ hT
      have htg₁ : BC.SubtypeTF.DescTgt_m186B D Δ τ t₁ := htg.trans hdt₁
      rcases hout with hx1 | hx2 | hj₁
      · /- X1: the reservation is transparent, recurse into its current -/
        obtain ⟨c', hc, hdc', hlc', hcong⟩ := hx1.cong
        have hc'τ : c'.lifetimes ⊆ τ.lifetimes := hlc'.trans hτ₁
        have hBa : BC.LftSet.ArlBound Γ Α τ (BC.LftSet.filterLe Γ a Α₁) :=
          BC.LftSet.ArlBound.trans hB₁' BC.LftSet.ArlBound.filterLe_m457I hτ₁
        have htgc : BC.SubtypeTF.DescTgt_m186B D Δ τ c' := htg₁.trans hdc'
        have hFX : Value.SrcFiltV_m584A Γ τ v R₁ (BC.LftSet.filterLe Γ a Α₁) :=
          (hF₁.trans hB₁ hT).trans BC.LftSet.ArlBound.filterLe_m457I subset_rfl
        have hlift : ∀ (X : PathElems) {Α₂ : BC.LftSet} {t₂ : BC.Ty},
            (∀ N' w', Write w X N' w' → BC.SubtypeTF D Δ Γ Α₂ N'.toBC t₂ →
              BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ a Α₁) w'.toBC c') →
            ∀ N' v', Write v (R₁ ++ .loan :: X) N' v' → BC.SubtypeTF D Δ Γ Α₂ N'.toBC t₂ →
              BC.SubtypeTF D Δ Γ Α v'.toBC τ := by
          intro X Α₂ t₂ hin N' v' hw hN'
          obtain ⟨w', hw₁, hw₀⟩ := Write.throughRes_m515I hru hw
          refine hreb₁ _ v' hw₀ ?_
          rw [Value.toBC_resLoanTrue_m515I]
          exact hcong _ (hin N' w' hw₁ hN')
        have hrw : Read w R₂ M := Read.splitRes_m515I hru hrM
        have hlt : R₂.length < n := by
          simp only [List.length_append, List.length_cons] at hPn
          omega
        have hgw : w.VariantsGuarded_m637 := fun Q T n τs vs V hr =>
          hg (R₁ ++ .loan :: Q) T n τs vs V (Read.throughRes_m515I hru hr)
        rcases ih R₂ hlt w M _ c' hlw hgw hrw hwc hc with
          ⟨N, t₂, Α₂, hrN, hs₂, htg₂, hT₂, hB₂, hF₂, hr₂⟩ |
          ⟨P₁, P₂, N, t₂, Α₂, rfl, hrN, hj₂, htg₂, hT₂, hB₂, hr₂⟩ |
          ⟨P₁, P₂, ℓ', a₀', a', σ_p', w₂, vis', b₀', b', σ_f', σs', t₂, Α₂, rfl, hrN, hx₂, htg₂,
            hT₂, hB₂, hr₂⟩
        · exact .inl ⟨N, t₂, Α₂, Read.throughRes_m515I hru hrN, hs₂, htgc.trans htg₂,
            hT₂.trans hc'τ, BC.LftSet.ArlBound.trans hBa hB₂ hc'τ,
            Value.SrcFiltV_m584A.throughRes hs₁ hru hFX
              (fun _ hx => BC.LftSet.le_of_mem_filterLe hx) (hF₂.mono hc'τ) (hB₂.mono hc'τ),
            hlift R₂ hr₂⟩
        · refine .inr (.inl ⟨R₁ ++ .loan :: P₁, P₂, N, t₂, Α₂, by simp,
            Read.throughRes_m515I hru hrN, hj₂, htgc.trans htg₂, hT₂.trans hc'τ,
            BC.LftSet.ArlBound.trans hBa hB₂ hc'τ, hlift P₁ hr₂⟩)
        · refine .inr (.inr ⟨R₁ ++ .loan :: P₁, P₂, ℓ', a₀', a', σ_p', w₂, vis', b₀', b', σ_f',
            σs', t₂, Α₂, by simp, Read.throughRes_m515I hru hrN, hx₂, htgc.trans htg₂,
            hT₂.trans hc'τ, BC.LftSet.ArlBound.trans hBa hB₂ hc'τ, hlift P₁ hr₂⟩)
      · /- X2 at the reservation -/
        exact .inr (.inr ⟨R₁, R₂, ℓ, a₀, a, σ_p, w, vis, b₀, b, σ_f, σs, t₁, Α₁, rfl, hru, hx2,
          htg₁, hτ₁, hB₁', hreb₁⟩)
      · /- a node judgement at the reservation -/
        refine .inr (.inl ⟨R₁, .loan :: R₂, _, t₁, Α₁, rfl, hru, ?_, htg₁, hτ₁, hB₁', hreb₁⟩)
        rw [Value.toBC_resLoanTrue_m515I]
        exact hj₁
    · /- a node judgement above the reservation -/
      exact .inr (.inl ⟨P₁, P₂ ++ .loan :: R₂, N, t, Α', by rw [hP, List.append_assoc], hrN, hj,
        htg, hT, hB, hr⟩)

end ResDescF

end BorrowCheck.LLBCA

end

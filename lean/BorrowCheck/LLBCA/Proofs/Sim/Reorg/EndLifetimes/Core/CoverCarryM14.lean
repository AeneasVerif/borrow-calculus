module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.CoverCarryM13

/-!
# E3's moving-step residue reduced to the touched covers (round m14)

At a moving step, a subject whose cover at the source is untouched by the step's writes keeps it
(`Env.CoverUntouchedM14.carry_m14`). So `Env.CoverMovingM13` reduces to
`Env.CoverMovingRestM14`: covers only for the subjects of the target with no untouched cover at
the source (relocated subjects, subjects whose cover node is written at, above or below)
(`Env.CoverMovingM13.of_rest_m14`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (m14): **an untouched structural cover**: the subject at `π` in `s` has a structural
    cover whose node path is disjoint from every path of `ps`. -/
def Env.CoverUntouchedM14 (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (s : Env) (π : Path)
    (ps : List Path) : Prop :=
  ∃ (P₁ P₂ : PathElems) (c : Value) (Α : BC.LftSet) (inside : Bool) (m : Value),
    π.projs = P₁ ++ P₂ ∧ EnvRead s ⟨π.pos, P₁⟩ c ∧
    BC.Forgettable D Δ.toBC Θ Α inside c.toBC ∧ c.toBC.WellFormed D Δ.toBC ∧
    Value.BcSeeAt c P₂ m ∧ ∀ p ∈ ps, Path.Disjoint p ⟨π.pos, P₁⟩

/-- An untouched cover survives the write. -/
theorem Env.CoverUntouchedM14.carry_m14 {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {s t : Env} {π p : Path} {nv : Value} (h : Env.CoverUntouchedM14 D Δ Θ s π [p])
    (hw : EnvWrite s p nv t) : Env.SubjectCoveredBM12 D Δ Θ t π := by
  obtain ⟨P₁, P₂, c, Α, inside, m, hπ, hrc, hf, hwf, hsc, hd⟩ := h
  exact ⟨P₁, P₂, c, Α, inside, m, hπ,
    (EnvWrite.read_disjoint hw (hd p (by simp))).mpr hrc, hf, hwf, hsc⟩

/-- An untouched cover survives two writes. -/
theorem Env.CoverUntouchedM14.carry2_m14 {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {s Ω₁ t : Env} {π p₁ p₂ : Path} {nv₁ nv₂ : Value}
    (h : Env.CoverUntouchedM14 D Δ Θ s π [p₁, p₂]) (hw₁ : EnvWrite s p₁ nv₁ Ω₁)
    (hw₂ : EnvWrite Ω₁ p₂ nv₂ t) : Env.SubjectCoveredBM12 D Δ Θ t π := by
  obtain ⟨P₁, P₂, c, Α, inside, m, hπ, hrc, hf, hwf, hsc, hd⟩ := h
  have h₁ := (EnvWrite.read_disjoint hw₁ (hd p₁ (by simp))).mpr hrc
  exact ⟨P₁, P₂, c, Α, inside, m, hπ,
    (EnvWrite.read_disjoint hw₂ (hd p₂ (by simp))).mpr h₁, hf, hwf, hsc⟩

/-- Proof-only (m14): **the moving steps' covers, for the subjects with no untouched cover**
    (the residue of E3's moving steps after `Env.CoverUntouchedM14.carry_m14`). -/
structure Env.CoverMovingRestM14 (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (Cls : Env → Path → Prop) : Prop where
  mutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    ∀ π, Cls t π →
      ¬ Env.CoverUntouchedM14 D Δ Ξ s π [π_b, π_l] → Env.SubjectCoveredBM12 D Δ Ξ t π
  virtualMutLoan : ∀ {s t : Env} {π_l : Path} {α₀ α : Lifetime} {α' : Option Lifetime}
    {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    EnvRead s π_l (.virtualMutLoan α₀ α v τ_f τs) → BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α ∧ α' = some α) ∨ (BC.LftDead Ξ (some α) ∧ α' = none)) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v (τ_f :: τs) v_f →
    EnvWrite s π_l (.fakeMutLoan α' v_f) t →
    ∀ π, Cls t π →
      ¬ Env.CoverUntouchedM14 D Δ Ξ s π [π_l] → Env.SubjectCoveredBM12 D Δ Ξ t π
  mutBorrowCyclic : ∀ {s t : Env} {π_b : Path} {π_l : PathElems} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
    EnvWrite s π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) t →
    ∀ π, Cls t π →
      ¬ Env.CoverUntouchedM14 D Δ Ξ s π [π_b] → Env.SubjectCoveredBM12 D Δ Ξ t π
  pinnedMutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    ∀ π, Cls t π →
      ¬ Env.CoverUntouchedM14 D Δ Ξ s π [π_b, π_l] → Env.SubjectCoveredBM12 D Δ Ξ t π
  pinnedMutBorrowCyclic : ∀ {s t : Env} {π_b : Path} {π_l : PathElems} {vis_l : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {β α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvRead s (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
    EnvWrite s π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) t →
    ∀ π, Cls t π →
      ¬ Env.CoverUntouchedM14 D Δ Ξ s π [π_b] → Env.SubjectCoveredBM12 D Δ Ξ t π
  cyclicMutBorrow : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    EnvRead s π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead s π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) → Path.Disjoint π_b π_l →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) t →
    ∀ π, Cls t π →
      ¬ Env.CoverUntouchedM14 D Δ Ξ s π [π_b, π_l] → Env.SubjectCoveredBM12 D Δ Ξ t π
  resBorrowActivate : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {res_l res_b vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p : Value} {Α_b : BC.LftSet} {nl : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
    EnvRead s π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
    BC.LftDead Ξ (some α₀) → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p_b :: τ_s_b) v_p →
    nl.NoMB → nl.VariantsWf D Δ.toBC → nl.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC →
    EnvWrite s π_l nl Ω₁ →
    EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) t →
    ∀ π, Cls t π →
      ¬ Env.CoverUntouchedM14 D Δ Ξ s π [π_l, π_b] → Env.SubjectCoveredBM12 D Δ Ξ t π
  resBorrowCyclic : ∀ {s t : Env} {π_l : Path} {nv : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    (∃ (res_l vis : Bool) (ℓ : LoanId) (α₀ β₀ : Lifetime) (α_l β_l : Option Lifetime)
      (τ_p_l τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) (v_c : Value),
      EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
      BC.LftDead Ξ (some α₀) ∧
      nv.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC ∧
      Value.ResCyclicShapeM7 v_c nv) →
    EnvWrite s π_l nv t → ∀ π, Cls t π →
      ¬ Env.CoverUntouchedM14 D Δ Ξ s π [π_l] → Env.SubjectCoveredBM12 D Δ Ξ t π
  cyclicResBorrow : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τs τs' : List BC.Ty} {v_c v_p : Value} {Α_b : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
    EnvRead s π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p :: τs') v_p →
    EnvWrite s π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁ →
    EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) t →
    ∀ π, Cls t π →
      ¬ Env.CoverUntouchedM14 D Δ Ξ s π [π_l, π_b] → Env.SubjectCoveredBM12 D Δ Ξ t π
  cyclicResBorrowMutReturn : ∀ {s t : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_p v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) → BC.LftDead Ξ (some β₀) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_p (τ_f :: τs) v_f →
    EnvWrite s π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) t →
    ∀ π, Cls t π →
      ¬ Env.CoverUntouchedM14 D Δ Ξ s π [π_l] → Env.SubjectCoveredBM12 D Δ Ξ t π

/-- **E3's moving residue from its touched part** (m14). -/
theorem Env.CoverMovingM13.of_rest_m14 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {Cls : Env → Path → Prop} (hrest : Env.CoverMovingRestM14 D Δ Ξ Cls) :
    Env.CoverMovingM13 D Δ Ξ Cls where
  mutBorrowKill := by
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 π hc
    by_cases hu : Env.CoverUntouchedM14 D Δ Ξ s π [π_b, π_l]
    · exact hu.carry2_m14 h9 h11
    · exact hrest.mutBorrowKill h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 π hc hu
  virtualMutLoan := by
    intro s t π_l α₀ α α' v v_f τ_f τs Α_l h0 h1 h2 h3 h4 h5 h6 h7 h8 π hc
    by_cases hu : Env.CoverUntouchedM14 D Δ Ξ s π [π_l]
    · exact hu.carry_m14 h8
    · exact hrest.virtualMutLoan h0 h1 h2 h3 h4 h5 h6 h7 h8 π hc hu
  mutBorrowCyclic := by
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 π hc
    by_cases hu : Env.CoverUntouchedM14 D Δ Ξ s π [π_b]
    · exact hu.carry_m14 h9
    · exact hrest.mutBorrowCyclic h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 π hc hu
  pinnedMutBorrowKill := by
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 π hc
    by_cases hu : Env.CoverUntouchedM14 D Δ Ξ s π [π_b, π_l]
    · exact hu.carry2_m14 h9 h11
    · exact hrest.pinnedMutBorrowKill h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 π hc hu
  pinnedMutBorrowCyclic := by
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 π hc
    by_cases hu : Env.CoverUntouchedM14 D Δ Ξ s π [π_b]
    · exact hu.carry_m14 h9
    · exact hrest.pinnedMutBorrowCyclic h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 π hc hu
  cyclicMutBorrow := by
    intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 π hc
    by_cases hu : Env.CoverUntouchedM14 D Δ Ξ s π [π_b, π_l]
    · exact hu.carry2_m14 h7 h9
    · exact hrest.cyclicMutBorrow h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 π hc hu
  resBorrowActivate := by
    intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p Α_b nl h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 π hc
    by_cases hu : Env.CoverUntouchedM14 D Δ Ξ s π [π_l, π_b]
    · exact hu.carry2_m14 h12 h13
    · exact hrest.resBorrowActivate h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 π hc hu
  resBorrowCyclic := by
    intro s t π_l nv h0 h1 h2 h3 h4 h5 π hc
    by_cases hu : Env.CoverUntouchedM14 D Δ Ξ s π [π_l]
    · exact hu.carry_m14 h5
    · exact hrest.resBorrowCyclic h0 h1 h2 h3 h4 h5 π hc hu
  cyclicResBorrow := by
    intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 π hc
    by_cases hu : Env.CoverUntouchedM14 D Δ Ξ s π [π_l, π_b]
    · exact hu.carry2_m14 h8 h9
    · exact hrest.cyclicResBorrow h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 π hc hu
  cyclicResBorrowMutReturn := by
    intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l h0 h1 h2 h3 h4 h5 h6 h7 π hc
    by_cases hu : Env.CoverUntouchedM14 D Δ Ξ s π [π_l]
    · exact hu.carry_m14 h7
    · exact hrest.cyclicResBorrowMutReturn h0 h1 h2 h3 h4 h5 h6 h7 π hc hu

end BorrowCheck.LLBCA

end

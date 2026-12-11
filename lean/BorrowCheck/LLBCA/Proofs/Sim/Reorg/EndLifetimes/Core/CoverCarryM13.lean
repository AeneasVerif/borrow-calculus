module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.CoverCarryM12
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

/-!
# E3's per-step cover carry: the dispatcher (round m13)

`Env.CoveredRunBM13`: every subject of a class is covered structurally
(`Env.SubjectCoveredBM12`). Along one step of the run (`Env.CoveredRunBM13.step_m13`), the 16
in-place steps carry it (`Env.SubjectCoveredBM12.write_lower_m12`, with the shapes and lowerings
of `Env.ClassKillForms.step` and the showing steps of the written node); the ten moving steps and
the enlargement of cyclic sets are the named residue `Env.CoverMovingM13`. Along the run
(`ReorgEnd.Checked.coveredRunB_m13`) this is E3's `hstep` for structural covers, which imply E3's
covers (`Env.SubjectCoveredBM12.toCovered`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A node that shows nothing below itself keeps its showing steps under any rewrite. -/
theorem Value.BcSeeAt.of_noShow_m13 {old new : Value}
    (h : ∀ P m, Value.BcSeeAt old P m → P = []) :
    ∀ P m, Value.BcSeeAt old P m → ∃ m', Value.BcSeeAt new P m' := fun P m hs => by
  cases h P m hs
  exact ⟨new, .nil⟩

/-- Proof-only (m13): **every subject of the class `Cls` at `s` is covered structurally in `Θ`**. -/
def Env.CoveredRunBM13 (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx)
    (Cls : Env → Path → Prop) (s : Env) : Prop :=
  ∀ π, Cls s π → Env.SubjectCoveredBM12 D Δ Θ s π

/-- **A class's structural covers across an in-place write** (m13). -/
theorem Env.CoveredRunBM13.write_m13 {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {Cls : Env → Path → Prop} {s t : Env} {p : Path} {old new : Value}
    (h : Env.CoveredRunBM13 D Δ Θ Cls s) (hvw : Env.VariantsWf D Δ s)
    (hC : ∀ π, Cls t π → Cls s π)
    (hr : EnvRead s p old) (hw : EnvWrite s p new t) (hsh : old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Θ Α new.toBC old.toBC)
    (hsee : ∀ P m, Value.BcSeeAt old P m → ∃ m', Value.BcSeeAt new P m')
    (hwft : ∀ (q : Path) (c' : Value), EnvRead t q c' → c'.toBC.WellFormed D Δ.toBC) :
    Env.CoveredRunBM13 D Δ Θ Cls t :=
  fun π hc => (h π (hC π hc)).write_lower_m12 hr hw hsh hsub hvw hsee hwft

/-- **Writes keeping the BC view carry structural covers without well-formedness** (m14): as
    `Env.SubjectCoveredBM12.write_lower_m12` for a written node with the old node's BC view, whose
    ancestors keep theirs (`Write.toBC_congr`). -/
theorem Env.SubjectCoveredBM12.write_sameBC_m14 {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {s t : Env} {π p : Path} {old new : Value} (h : Env.SubjectCoveredBM12 D Δ Θ s π)
    (hr : EnvRead s p old) (hw : EnvWrite s p new t) (hsh : old.SameShape new)
    (heq : new.toBC = old.toBC)
    (hsee : ∀ P m, Value.BcSeeAt old P m → ∃ m', Value.BcSeeAt new P m') :
    Env.SubjectCoveredBM12 D Δ Θ t π := by
  obtain ⟨P₁, P₂, c, Α, inside, m, hπ, hrc, hf, hwf, hsc⟩ := h
  obtain ⟨pp, Pp⟩ := p
  by_cases hd : Path.Disjoint ⟨pp, Pp⟩ ⟨π.pos, P₁⟩
  · exact ⟨P₁, P₂, c, Α, inside, m, hπ, (EnvWrite.read_disjoint hw hd).mpr hrc, hf, hwf, hsc⟩
  · have hd' : Path.IsPrefix ⟨pp, Pp⟩ ⟨π.pos, P₁⟩ ∨ Path.IsPrefix ⟨π.pos, P₁⟩ ⟨pp, Pp⟩ := by
      by_cases h1 : Path.IsPrefix ⟨pp, Pp⟩ ⟨π.pos, P₁⟩
      · exact .inl h1
      · exact .inr (Classical.byContradiction fun h2 => hd ⟨h1, h2⟩)
    rcases hd' with ⟨hpos, R, hR⟩ | ⟨hpos, R, hR⟩
    · -- the write is at or above the cover's node
      simp only at hpos hR
      subst hpos
      rcases R with _ | ⟨e, S⟩
      · -- at the node
        simp only [List.append_nil] at hR
        subst hR
        cases EnvRead.det hr hrc
        have hrt : EnvRead t ⟨π.pos, Pp⟩ new := by
          have h' := (EnvWrite.read_append (π' := []) (r := new) hw).mpr (.base rfl rfl)
          simpa using h'
        obtain ⟨m', hm'⟩ := hsee _ _ hsc
        exact ⟨Pp, P₂, new, Α, inside, m', hπ, hrt, heq ▸ hf, heq ▸ hwf, hm'⟩
      · -- strictly above: the node is read through the same children
        subst hR
        obtain ⟨y, hy, hyc⟩ := EnvRead.split hrc
        cases EnvRead.det hy hr
        have hyc' : Read new (e :: S) c := (hsh.read).mpr hyc
        have hrt : EnvRead t ⟨π.pos, Pp ++ e :: S⟩ c := (EnvWrite.read_append hw).mpr hyc'
        exact ⟨Pp ++ e :: S, P₂, c, Α, inside, m, hπ, hrt, hf, hwf, hsc⟩
    · -- the write is strictly below or at the node
      simp only at hpos hR
      subst hpos
      subst hR
      obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := EnvWrite.split hw
      cases EnvRead.det hr₁ hrc
      obtain ⟨y, hy, hyo⟩ := EnvRead.split hr
      cases EnvRead.det hy hrc
      have hrt : EnvRead t ⟨π.pos, P₁⟩ v₁' := by
        have h' := (EnvWrite.read_append (π' := []) (r := v₁') hw₀).mpr (.base rfl rfl)
        simpa using h'
      obtain ⟨m', hm'⟩ := Value.BcSeeAt.write_m12 hsee hsc hw₁ hyo
      have hbc := Write.toBC_congr hw₁ hyo heq
      exact ⟨P₁, P₂, v₁', Α, inside, m', hπ, hrt, hbc ▸ hf, hbc ▸ hwf, hm'⟩

/-- **A childless node survives a same-shape write elsewhere** (m14). -/
theorem EnvRead.keep_leaf_m14 {s t : Env} {p q : Path} {old new x : Value}
    (hw : EnvWrite s p new t) (hr : EnvRead s p old) (hsh : old.SameShape new)
    (hq : EnvRead s q x) (hleaf : ∀ e, x.childAt e = none) (hne : q ≠ p) : EnvRead t q x := by
  by_cases hd : Path.Disjoint p q
  · exact (EnvWrite.read_disjoint hw hd).mpr hq
  obtain ⟨pp, Pp⟩ := p
  obtain ⟨qp, Qp⟩ := q
  by_cases hpq : Path.IsPrefix ⟨pp, Pp⟩ ⟨qp, Qp⟩
  · obtain ⟨hpos, R, hR⟩ := hpq
    simp only at hpos hR
    subst hpos hR
    cases R with
    | nil => exact absurd (by simp) hne
    | cons e S =>
        obtain ⟨y, hy, hyx⟩ := EnvRead.split hq
        cases EnvRead.det hy hr
        exact (EnvWrite.read_append hw).mpr ((hsh.read).mpr hyx)
  · have hqp : Path.IsPrefix ⟨qp, Qp⟩ ⟨pp, Pp⟩ :=
      Classical.byContradiction fun h2 => hd ⟨hpq, h2⟩
    obtain ⟨hpos, R, hR⟩ := hqp
    simp only at hpos hR
    subst hpos hR
    cases R with
    | nil => exact absurd ⟨rfl, [], by simp⟩ hpq
    | cons e S =>
        exfalso
        obtain ⟨y, hy, hyo⟩ := EnvRead.split hr
        cases EnvRead.det hy hq
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hyo
        rw [hleaf e] at hc
        cases hc

/-- **Enlarging the cyclic sets carries structural covers** (m14): it rewrites a cyclic pair with
    a larger set, keeping children, BC views (`Value.toBC` ignores the sets) and showing steps
    (cyclic nodes show nothing). -/
theorem Env.SubjectCoveredBM12.enlarge_m14 {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ Γ : BC.LftCtx}
    {s t : Env} {π : Path} (he : EnlargeCyclicSets Γ s t) :
    Env.SubjectCoveredBM12 D Δ Θ s π → Env.SubjectCoveredBM12 D Δ Θ t π := by
  induction he with
  | refl => exact id
  | tail _ hlast ih =>
      refine fun h => ?_
      have h₀ := ih h
      cases hlast with
      | @mutable _ _ vis _ _ _ _ _ _ _ _ _ _ _ _ _ hrb hrl _ _ hw₁ hw₂ =>
          have h₁ := h₀.write_sameBC_m14 hrb hw₁
            (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
              (fun e => by cases e with | _ => rfl) (fun e => by cases e with | _ => rfl)
              (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
            (by simp only [Value.toBC])
            (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl)
          have hrl' := EnvRead.keep_leaf_m14 hw₁ hrb
            (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
              (fun e => by cases e with | _ => rfl) (fun e => by cases e with | _ => rfl)
              (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) hrl
            (fun e => by cases e with | _ => rfl) (fun he => by subst he; cases EnvRead.det hrl hrb)
          exact h₁.write_sameBC_m14 hrl' hw₂
            (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
              (fun e => by cases e with | _ => rfl) (fun e => by cases e with | _ => rfl)
              (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
            (by cases vis with | _ => simp only [Value.toBC])
            (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl)
      | @reserved _ _ vis _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrl hrb _ _ hw₁ hw₂ =>
          have h₁ := h₀.write_sameBC_m14 hrl hw₁
            (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
              (fun e => by cases e with | _ => rfl) (fun e => by cases e with | _ => rfl)
              (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
            (by cases vis with | _ => simp only [Value.toBC])
            (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl)
          have hrb' := EnvRead.keep_leaf_m14 hw₁ hrl
            (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
              (fun e => by cases e with | _ => rfl) (fun e => by cases e with | _ => rfl)
              (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) hrb
            (fun e => by cases e with | _ => rfl) (fun he => by subst he; cases EnvRead.det hrb hrl)
          exact h₁.write_sameBC_m14 hrb' hw₂
            (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
              (fun e => by cases e with | _ => rfl) (fun e => by cases e with | _ => rfl)
              (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun))
            (by simp only [Value.toBC])
            (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl)

/-- Proof-only (m13): **E3's carry at the moving steps**
    (the named residue of the per-step carry): the moving steps of `Env.ClassKillFormsMoving`,
    with structural covers in place of kill-forms and the class's stability along the step (the
    enlargement of the cyclic sets is proved, `Env.SubjectCoveredBM12.enlarge_m14`).
    Truth per step: `reports/bc3-w2-m11.md` §3.2 (TRUE-argued on the covered slots and for the
    cyclic conversions, open at L1 for relocated subjects). -/
structure Env.CoverMovingM13 (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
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
    Env.CoveredRunBM13 D Δ Ξ Cls t
  virtualMutLoan : ∀ {s t : Env} {π_l : Path} {α₀ α : Lifetime} {α' : Option Lifetime}
    {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    EnvRead s π_l (.virtualMutLoan α₀ α v τ_f τs) → BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α ∧ α' = some α) ∨ (BC.LftDead Ξ (some α) ∧ α' = none)) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v (τ_f :: τs) v_f →
    EnvWrite s π_l (.fakeMutLoan α' v_f) t →
    Env.CoveredRunBM13 D Δ Ξ Cls t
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
    Env.CoveredRunBM13 D Δ Ξ Cls t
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
    Env.CoveredRunBM13 D Δ Ξ Cls t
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
    Env.CoveredRunBM13 D Δ Ξ Cls t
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
    Env.CoveredRunBM13 D Δ Ξ Cls t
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
    Env.CoveredRunBM13 D Δ Ξ Cls t
  resBorrowCyclic : ∀ {s t : Env} {π_l : Path} {nv : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    (∃ (res_l vis : Bool) (ℓ : LoanId) (α₀ β₀ : Lifetime) (α_l β_l : Option Lifetime)
      (τ_p_l τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) (v_c : Value),
      EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
      BC.LftDead Ξ (some α₀) ∧
      nv.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC ∧
      Value.ResCyclicShapeM7 v_c nv) →
    EnvWrite s π_l nv t → Env.CoveredRunBM13 D Δ Ξ Cls t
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
    Env.CoveredRunBM13 D Δ Ξ Cls t
  cyclicResBorrowMutReturn : ∀ {s t : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_p v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → Env.CoveredRunBM13 D Δ Ξ Cls s →
    (∀ π, Cls t π → Cls s π) →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) → BC.LftDead Ξ (some β₀) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_p (τ_f :: τs) v_f →
    EnvWrite s π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) t →
    Env.CoveredRunBM13 D Δ Ξ Cls t

/-- **E3's carry along one step** (m13): the in-place steps carry the class's structural covers
    (`Env.CoveredRunBM13.write_m13`, with the shapes and lowerings of `Env.ClassKillForms.step` and
    the written node's showing steps), given the class's stability (`hC`) and the target's BC
    well-formedness (`hwft`); the moving steps and the enlargement of the cyclic sets are the
    residue `Env.CoverMovingM13`. -/
theorem Env.CoveredRunBM13.step_m13 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {Cls : Env → Path → Prop} {s t : Env} (hcov : Env.CoveredRunBM13 D Δ Ξ Cls s)
    (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ) (hst : DirectReorgEnd D Δ Ξ s t)
    (hC : ∀ π, Cls t π → Cls s π)
    (hwft : ∀ (q : Path) (c' : Value), EnvRead t q c' → c'.toBC.WellFormed D Δ.toBC)
    (hmove : Env.CoverMovingM13 D Δ Ξ Cls) : Env.CoveredRunBM13 D Δ Ξ Cls t := by
  cases hst with
  | @deadMutBorrow _ _ _ _ _ _ v? hr hw =>
      cases v? with
      | none =>
          obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
          refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
            (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
      | some w =>
          obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
          refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
            (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | @deadShrBorrow _ _ _ _ v? hr hw =>
      cases v? with
      | none =>
          obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
          refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
            (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hv.1) (.reflOld rfl)
      | some w =>
          obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
          refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
            (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hv.1) (.reflOld rfl)
  | shrBorrowKeep hr hd _ hw =>
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | shrBorrowKill hr hd hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe (hd.leDead hv.1)) (.reflOld rfl)
  | @shrLoan ρ vis ℓ α v hr _ hw =>
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (fun _ _ h => by
          cases h with
          | nil => exact ⟨_, .nil⟩
          | shrLoan hs => exact ⟨_, .shrLoan hs⟩) hwft
      cases vis with
      | false => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | mutBorrowKeep hr hd _ hw =>
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (fun _ _ h => ?_) hwft
      · simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
      · cases h with
        | nil => exact ⟨_, .nil⟩
        | mutBorrow hs => exact ⟨_, .mutBorrow hs⟩
  | fakeMutLoan hr _ hw =>
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (fun _ _ h => by
          cases h with
          | nil => exact ⟨_, .nil⟩
          | fakeMutLoan hs => exact ⟨_, .fakeMutLoan hs⟩) hwft
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | cyclicMutBorrowKeep hr hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | pinnedMutBorrowReset hr _ hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  | @cyclicMutLoan ρ vis ℓ Αc α τf τs hr _ hw =>
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
      cases vis with
      | false => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | @resBorrowKeep ρ res ℓ α₀ α β₀ β τp τf0 τf τs hr hd _ hw =>
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
      cases res with
      | false =>
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
      | true =>
          simp only [Value.toBC]
          exact .resBorrow (α := some α) (α' := some α) rfl rfl (.reflOld rfl) (.deadLe hd)
            (.reflOld rfl) (.reflOld rfl)
  | cyclicResBorrowKeep hr hd _ hw =>
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | activatedResBorrow hr hα hβ hw =>
      subst hα hβ
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
      simp only [Value.toBC]
      exact .resBorrow rfl rfl (BC.LftEq.endLifetime _ _).2 (BC.LftEq.endLifetime _ _).1
        (.reflOld rfl) (.reflOld rfl)
  | @resLoanKeep ρ res vis ℓ α₀ β₀ α β τp τf τs vc hr hd _ hw =>
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => cases res with | _ => rfl)
        (fun e => by cases e with | _ => cases res with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
      cases res with
      | false =>
          cases vis with | false | true => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
  | activatedResLoan hr hα hβ hw =>
      subst hα hβ
      refine hcov.write_m13 hwf.variantsWf hC hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
        (Value.BcSeeAt.of_noShow_m13 fun _ _ h => by cases h with | nil => rfl) hwft
      simp only [Value.toBC]
      exact .resLoan rfl rfl (BC.LftEq.endLifetime _ _).1 (BC.LftEq.endLifetime _ _).2
        (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
  | enlargeCyclicSets he => exact fun π hc => (hcov π (hC π hc)).enlarge_m14 he
  | mutBorrowKill hrb hrl hdisj hα₀ hα' hw₁ _ _ hseq hw₂ =>
      exact hmove.mutBorrowKill hwf hΞ hcov hC hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂
  | virtualMutLoan hr hα₀ hα' _ _ hseq hw =>
      exact hmove.virtualMutLoan hwf hΞ hcov hC hr hα₀ hα' hseq hw
  | mutBorrowCyclic hrb hrl hα₀ hα' hwc hw =>
      exact hmove.mutBorrowCyclic hwf hΞ hcov hC hrb hrl hα₀ hα' hwc hw
  | pinnedMutBorrowKill hrb hrl hdisj hα₀ hα' hw₁ _ _ hseq hw₂ =>
      exact hmove.pinnedMutBorrowKill hwf hΞ hcov hC hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂
  | pinnedMutBorrowCyclic hrb hrl hα₀ hα' hwc hw =>
      exact hmove.pinnedMutBorrowCyclic hwf hΞ hcov hC hrb hrl hα₀ hα' hwc hw
  | cyclicMutBorrow hrb hrl hdisj hw₁ _ _ hseq hw₂ =>
      exact hmove.cyclicMutBorrow hwf hΞ hcov hC hrb hrl hdisj hw₁ hseq hw₂
  | resBorrowActivate hrl hrb hα₀ hdisj _ _ hseq hvb hvb' hβ hvis hvl hvl' hvl'' hw₁ hw₂ =>
      subst hvb hvb' hβ hvis hvl hvl' hvl''
      refine hmove.resBorrowActivate hwf hΞ hcov hC hrl hrb hα₀ hdisj hseq ?_
        Value.resBorrowActivate_loan_variantsWf ?_ hw₁ hw₂
      · exact Value.resBorrowActivate_loan_noMB
      · exact Value.resBorrowActivate_loan_toBC
  | resBorrowCyclic hrl hrc hα₀ hvb hvb' hwc hβ hvis hvl hvl' hvl'' hw =>
      subst hvb hvb' hβ hvis hvl hvl'
      exact hmove.resBorrowCyclic hwf hΞ hcov hC ⟨_, _, _, _, _, _, _, _, _, _, _, hrl, hα₀,
        Value.resBorrowCyclic_loan_toBC hrc hwc hvl'', Value.resCyclicShape_m7 hrc hwc hvl''⟩ hw
  | cyclicResBorrow hrl hrb hdisj _ _ hseq hw₁ hw₂ =>
      exact hmove.cyclicResBorrow hwf hΞ hcov hC hrl hrb hdisj hseq hw₁ hw₂
  | cyclicResBorrowMutReturn hrl _ hβ₀ _ _ _ _ hseq hβ' hv' hw =>
      subst hβ' hv'
      exact hmove.cyclicResBorrowMutReturn hwf hΞ hcov hC hrl hβ₀ hseq hw

/-- **E3's carry along a checked run, for structural covers** (m13): the per-step carry
    (`Env.CoveredRunBM13.step_m13`) at each step, given the class's stability, the BC
    well-formedness of each step's target, and the residue at the moving steps. With
    `Env.SubjectCoveredBM12.toCovered`, this is `ReorgEnd.Checked.coveredRun`'s `hstep` for the
    structural covers. -/
theorem ReorgEnd.Checked.coveredRunB_m13 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {Cls : Env → Path → Prop}
    (hC : ∀ {s t : Env}, DirectReorgEnd D Δ Ξ s t → ∀ π, Cls t π → Cls s π)
    (hwft : ∀ {s t : Env}, DirectReorgEnd D Δ Ξ s t →
      ∀ (q : Path) (c' : Value), EnvRead t q c' → c'.toBC.WellFormed D Δ.toBC)
    (hmove : Env.CoverMovingM13 D Δ Ξ Cls) :
    ∀ {s u : Env}, ReorgEnd.Checked D Δ Ξ s u → Env.CoveredRunBM13 D Δ Ξ Cls s →
      Env.CoveredRunBM13 D Δ Ξ Cls u := by
  intro s u hs
  induction hs with
  | refl => exact id
  | @tail b c _ hlast ih =>
      obtain ⟨hwfs, -, hst, Γ₀, Alpha, Ω_r, heq, -⟩ := hlast
      have hΞ : Env.hctx Ξ b = Ξ := by
        rw [heq, Env.hctx_idem]
      exact fun h => (ih h).step_m13 hwfs hΞ hst (hC hst) (hwft hst) hmove

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.NfSynDepth372
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RevealDrf310

@[expose] public section

/-! # The per-depth syntactic clauses across DEAD-RIGHT-F and the reveal's run (round m372B)

Proof-only (`reports/bc3-wB-m372.md`, goal 3). A DEAD-RIGHT-F step (`Env.FoldDeadRightAtFH_m301B`,
in any frame) writes a dead borrow keeping the old borrow below it, off every folded spine and no
subject: a leaf for both clauses at any offset and gate. So the reveal's run of DEAD-RIGHT-F steps
(`Env.RevealDrfStepU_m310B`, keeping the hidden lifetimes and anchor pairs) carries the per-depth
clauses (`Env.SynStep_m372B`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **`outer_mb_syn` from an offset on across a DEAD-RIGHT-F step** (relaxed form). -/
theorem Env.MbSynN_m372B.foldDeadRightFH_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat}
    {g : Lifetime → Prop} {E : Env} {i : Nat} {Ω Ω' : Env}
    (hfd : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω') (h : Env.MbSynN_m372B n g E Ω) :
    Env.MbSynN_m372B n g E Ω' := by
  obtain ⟨x, root, out, Q, T, nn, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrM, hwP, -, -, -, -, -, rfl⟩ := hfd
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK₁ : Write (.adt T nn false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      (.adt T nn false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl hget' rfl rfl hwP
  have hrK₁ : Read (.adt T nn false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .fieldAdt rfl hget' rfl hrM
  exact h.leaf_m372B hget (hrK.append hrK₁) (Write.append hrK hwK₁ hwK)
    (fun _ _ hs => by simp [Value.FoldedSpineAlong] at hs) (Value.notMb_of_m366A rfl)

/-- **`outer_nf_syn` from an offset on across a DEAD-RIGHT-F step** (relaxed form). -/
theorem Env.NfSynN_m372B.foldDeadRightFH_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {n : Nat}
    {g : Lifetime → Prop} {E : Env} {i : Nat} {Ω Ω' : Env}
    (hfd : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω') (h : Env.NfSynN_m372B n g E Ω) :
    Env.NfSynN_m372B n g E Ω' := by
  obtain ⟨x, root, out, Q, T, nn, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrM, hwP, -, -, -, -, -, rfl⟩ := hfd
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK₁ : Write (.adt T nn false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      (.adt T nn false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl hget' rfl rfl hwP
  have hrK₁ : Read (.adt T nn false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: P)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .fieldAdt rfl hget' rfl hrM
  exact h.leaf_m372B hget (hrK.append hrK₁) (Write.append hrK hwK₁ hwK)
    (fun _ _ hs => by simp [Value.FoldedSpineAlong] at hs)
    (Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he))

/-- A DEAD-RIGHT-F step updates one binding. -/
theorem Env.FoldDeadRightAtFH_m301B.update_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hfd : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω') : ∃ out, Ω' = Ω.update i out := by
  obtain ⟨-, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, rfl⟩ := hfd
  exact ⟨out, rfl⟩

/-- **The per-depth step across a DEAD-RIGHT-F step** keeping the hidden lifetimes and anchors. -/
theorem Env.SynStep_m372B.of_foldDeadRightFH_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env} (hfd : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω')
    (hH : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden) (hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) :
    Env.SynStep_m372B Ω Ω' := by
  obtain ⟨out, hΩ⟩ := hfd.update_m372B
  have hoff : ∀ k, Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω := fun k => by
    rw [hΩ]
    exact Env.outOffset_update_m372B k Ω i out
  exact ⟨fun F k hK => Env.MbSynK_m372B.of_N_m372B (hK.foldDeadRightFH_m372B hfd) (hoff _) hH hA,
    fun F k hK => Env.NfSynK_m372B.of_N_m372B (hK.foldDeadRightFH_m372B hfd) (hoff _) hH hA⟩

/-- **The per-depth step along the reveal's run of DEAD-RIGHT-F steps.** -/
theorem Env.revealDrfRun_synStep_m372B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hrun : Relation.ReflTransGen (Env.RevealDrfStepU_m310B D Δ Γ Φ) Ω Ω') :
    Env.SynStep_m372B Ω Ω' := by
  have key : ∀ X, Relation.ReflTransGen (Env.RevealDrfStepU_m310B D Δ Γ Φ) Ω X →
      Env.SimInvariant D Δ Γ [] X ∧ Env.SynStep_m372B Ω X := by
    intro X hX
    induction hX with
    | refl => exact ⟨hinv, Env.SynStep_m372B.refl Ω⟩
    | @tail Y Z _ hs ih =>
        obtain ⟨hinvX, hSX⟩ := ih
        obtain ⟨⟨-, hinv', -, hhid, hanc, -⟩, -⟩ := Env.RevealDrfStepU_m310B.carry hinvX hs
        have hH : ∀ x ∈ Y.hidden, x ∈ Z.hidden := fun x hx => by rw [hhid]; exact hx
        have hA : ∀ p ∈ Y.anchors, p ∈ Z.anchors := fun p hp => (hanc p).mpr hp
        refine ⟨hinv', hSX.trans ?_⟩
        rcases hs with ⟨i, -, hfd, -⟩ | ⟨i, -, hfd, -⟩ | ⟨i, -, hfd, -⟩
        · exact Env.SynStep_m372B.of_foldDeadRightFH_m372B hfd.toFH_m301B hH hA
        · exact Env.SynStep_m372B.of_foldDeadRightFH_m372B hfd hH hA
        · exact Env.SynStep_m372B.of_foldDeadRightFH_m372B hfd hH hA
  exact (key Ω' hrun).2

end BorrowCheck.LLBCA

end

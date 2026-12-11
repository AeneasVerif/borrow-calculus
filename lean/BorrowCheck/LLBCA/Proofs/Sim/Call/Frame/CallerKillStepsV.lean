module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackCarry

/-!
# FKS v2, O3: the carried outer-view kill-steps across writes

`frozen_kill_steps` v2 (`reports/bc3-spec-fks-v2.md` §1.1) adds a second conjunct: a live
mutable borrow outside the current frame whose initial lifetime is not hidden and whose current
lifetime `a` is not frozen keeps its kill-step at `a`. Across a call it is carried as
`Env.CallerKillStepsV` (`Env.KillCarry.stepsV`). This file gives its carry across a write: above
the written path the contents of the mutable borrows lower, at and below it the clauses are given
(`Env.CallerKillStepsVBelow`), at every depth below the current frame (the twins of
`Env.CallerKillSteps.write_le_below`, `Env.KillStepsCarry.one_write` and
`Env.KillStepsCarry.two_writes`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only: the clauses of `Env.CallerKillStepsV` at the live mutable borrows read at
    `π ++ S`. -/
def Env.CallerKillStepsVBelow (D : BC.DeclCtx) (Δ : TyVarCtx) (P : Lifetime → Lifetime → Prop)
    (Ξ : BC.LftCtx) (Ω : Env) (π : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω (π ++ S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath (π ++ S) →
    Ω.OutsideCurFrame (π ++ S) → P α₀ a → HasType D Δ (Ξ.killOpt (some a)) ∅ w τ_p

/-- Fewer tracked pairs and a weaker typing context keep the clauses below a path. -/
theorem Env.CallerKillStepsVBelow.mono {P P' : Lifetime → Lifetime → Prop} {Ξ Ξ' : BC.LftCtx}
    {Ω : Env} {π : Path} (h : Env.CallerKillStepsVBelow D Δ P Ξ Ω π)
    (hP : ∀ α₀ a, P' α₀ a → P α₀ a) (hle : BC.Ctx.Le Ξ Ξ') :
    Env.CallerKillStepsVBelow D Δ P' Ξ' Ω π :=
  fun S ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP' =>
    HasType.mono (hle.kill (some a)) (h S ℓ α₀ a τ_p_0 τ_p w hr hnv hout (hP α₀ a hP'))

/-- The clauses below a path whose written value has no mutable borrow hold vacuously. -/
theorem Env.CallerKillStepsVBelow.of_noMutBorrow {P : Lifetime → Lifetime → Prop}
    {Ξ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {new : Value} (hw : EnvWrite Ω π new Ω')
    (hno : new.NoMutBorrow) : Env.CallerKillStepsVBelow D Δ P Ξ Ω' π := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx
  obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
  obtain rfl := EnvRead.det hv₁ hw.read_written
  exact absurd hrx (hno S ℓ α₀ (some a) τ_p_0 τ_p w)

/-- **The outer-view kill-steps across a write whose BC view lowers**, given the clauses at and
    below the written path (twin of `Env.CallerKillSteps.write_le_below`). -/
theorem Env.CallerKillStepsV.write_le_below {P : Lifetime → Lifetime → Prop} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.CallerKillStepsV D Δ P Ξ Ω) {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ Ω ∨ new.toBC = old.toBC)
    (hin : Env.CallerKillStepsVBelow D Δ P Ξ Ω' π) : Env.CallerKillStepsV D Δ P Ξ Ω' := by
  have hout : ∀ ρ : Path, Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ := by
    intro ρ
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        unfold Env.OutsideCurFrame
        rw [Env.curFrame_bindings_length_update]
  intro π_b ℓ a₀ a p₀ p w hx hnv hout' hP
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    exact hin S ℓ a₀ a p₀ p w hx hnv hout' hP
  have hout₀ : Ω.OutsideCurFrame π_b := (hout _).mp hout'
  have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
    fun e S hh => hbelow ⟨e :: S, hh⟩
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun hv => hnv ((hw.visiblePath_iff _ hρ).mpr hv)
  rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
  · exact h π_b ℓ a₀ a p₀ p w hx₀ hnv₀ hout₀ hP
  · exact absurd ⟨S, hS⟩ hbelow
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        have hread₀ : Read w₀ S old := by
          obtain ⟨πp, πP⟩ := π
          obtain ⟨bp, bP⟩ := π_b
          have hpos : πp = bp := congrArg Path.pos hS
          have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
          subst hpos hprojs
          obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
          obtain rfl := EnvRead.det hm hy
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          exact hcs
        have hle : ∀ Α, BC.Subtype D Δ.toBC Ξ Α w.toBC w₀.toBC :=
          by
            rcases hvw with hvw | heq
            · exact hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
            · exact fun _ => .reflOld (Write.toBC_congr hw₀ hread₀ heq)
        have h₀ := h π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hout₀ hP
        unfold HasType at h₀ ⊢
        exact ((hle ∅).mono (BC.Ctx.Le.kill_self _ _)).trans h₀

/-- **A write at every depth below the current frame** (twin of
    `Env.CallerKillSteps.iterate_write`). -/
theorem Env.CallerKillStepsV.iterate_write {P : Lifetime → Lifetime → Prop} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {old new : Value} (k : Nat)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ Ω ∨ new.toBC = old.toBC)
    (hin : ∀ π', π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      EnvWrite (Env.outFrames^[k] Ω) π' new (Env.outFrames^[k] Ω') →
      Env.CallerKillStepsVBelow D Δ P Ξ (Env.outFrames^[k] Ω') π')
    (h : Env.CallerKillStepsV D Δ P Ξ (Env.outFrames^[k] Ω)) :
    Env.CallerKillStepsV D Δ P Ξ (Env.outFrames^[k] Ω') := by
  rcases EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq]
    exact h
  · exact h.write_le_below hr' hw' hsub (hvw.imp_left fun h => Env.VariantsWf.iterate_outFrames h k) (hin π' hp hq hw')

/-- Proof-only: the clauses of `Env.CallerKillStepsV` below the projections of `π` in the frames
    below the current one, at every depth, in the state `Ω'` a step from `Ω` reaches, typed in
    the thawed run context (twin of `Env.KillCarryBelow`), for the pairs one of whose lifetimes
    is outside the caller frozen set `Φ k` of the depth. -/
def Env.KillCarryBelowV (D : BC.DeclCtx) (Δ : TyVarCtx) (Φ : Nat → Finset Lifetime)
    (Ξ : BC.LftCtx) (Ω Ω' : Env) (π : Path) : Prop :=
  ∀ (k : Nat) (π' : Path), π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
    Env.CallerKillStepsVBelow D Δ (fun α₀ a => α₀ ∉ Φ k ∨ a ∉ Φ k)
      ((Env.hctx Ξ Ω).thaw.extend Ω.hidden [])
      (Env.outFrames^[k] Ω') π'

/-- **The outer-view carry across a step made of one lowering write of a value without mutable
    borrows**, the run context `Env.hctx Ξ` being kept. -/
theorem Env.KillStepsCarryV.write_noMB {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hno : new.NoMutBorrow)
    (hvw : Env.VariantsWf D Δ Ω ∨ new.toBC = old.toBC) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := Env.KillStepsCarryV.of_pairs_m290B fun k _ _ hk =>
  (Env.CallerKillStepsV.iterate_write k hr hw
    (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω)) hvw
    (fun _ _ _ hw' => .of_noMutBorrow hw' hno)
    (hk.mono (fun _ _ => id) (Env.hctx_thaw_le_run Ξ Ω))).mono (fun _ _ => id)
    (Env.hctx_run_le_thaw hK)

/-- **The outer-view carry across a step made of one lowering write**, given the clauses below
    it, the run context `Env.hctx Ξ` being kept (twin of `Env.KillStepsCarry.one_write`). -/
theorem Env.KillStepsCarryV.one_write {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new.toBC old.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hin : Env.KillCarryBelowV D Δ Φ Ξ Ω Ω' π)
    (hvw : Env.VariantsWf D Δ Ω ∨ new.toBC = old.toBC) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := Env.KillStepsCarryV.of_pairs_m290B fun k _ hP hk =>
  (Env.CallerKillStepsV.iterate_write k hr hw
    (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω)) hvw
    (fun π' hp hq _ => (hin k π' hp hq).mono (fun _ _ h => hP _ _ h) (BC.Ctx.Le.refl _))
    (hk.mono (fun _ _ => id) (Env.hctx_thaw_le_run Ξ Ω))).mono (fun _ _ => id)
    (Env.hctx_run_le_thaw hK)

/-- **The outer-view carry across a step made of two lowering writes**, the first one writing no
    mutable borrow, given the clauses below the second one (twin of
    `Env.KillStepsCarry.two_writes`). -/
theorem Env.KillStepsCarryV.two_writes {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {π₀ π₁ : Path} {old₀ new₀ old₁ new₁ : Value} (hr₀ : EnvRead Ω π₀ old₀)
    (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hsub₀ : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new₀.toBC old₀.toBC)
    (hno₀ : new₀.NoMutBorrow) (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω')
    (hsub₁ : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α new₁.toBC old₁.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω') (hin : Env.KillCarryBelowV D Δ Φ Ξ Ω Ω' π₁)
    (hvw : Env.VariantsWf D Δ Ω) (hvn₀ : new₀.VariantsWf D Δ.toBC) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := Env.KillStepsCarryV.of_pairs_m290B fun k _ hP hk => by
  have h₁ := Env.CallerKillStepsV.iterate_write k hr₀ hw₀
    (fun Α => (hsub₀ Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (.inl hvw)
    (fun _ _ _ hw' => .of_noMutBorrow hw' hno₀)
    (hk.mono (fun _ _ => id) (Env.hctx_thaw_le_run Ξ Ω))
  refine (Env.CallerKillStepsV.iterate_write k hr₁ hw₁
    (fun Α => (hsub₁ Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (.inl (hw₀.variantsWf hvw hvn₀))
    (fun π' hp hq _ => ?_) h₁).mono
    (fun _ _ => id) (Env.hctx_run_le_thaw hK)
  exact (hin k π' (by rw [← EnvWrite.outOffset_eq hw₀ k]; exact hp) hq).mono
    (fun _ _ h => hP _ _ h) (BC.Ctx.Le.refl _)

end BorrowCheck.LLBCA.Call

end

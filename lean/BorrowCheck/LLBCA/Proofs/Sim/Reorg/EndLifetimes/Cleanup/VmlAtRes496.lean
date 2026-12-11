module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkDescX469

/-!
# VML-AT-RES: an ARL escape AT the reservation is the self-typed VML's data (round m496I, P5d)

`reports/bc3-wI-m496.md` (investigator m496I: SITE-ALIGN is false at a reachable live-α state; AD-1 of
row `Env.ProgressOpen.arlDescent_m140D` is discharged instead by the RF branch's self-typed VML written
at the reservation). Ported verbatim from the scratch
`bcsr-par/w4/lean/BorrowCheck/LLBCA/Proofs/Tests/M496IVmlAtResKitScratch.lean` by round m497B
(`reports/bc3-wB-m497.md`). The walk step itself is `Env.progress_vmlAtRes_m496I` in
`Cleanup/PostWalkKit.lean`. Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A target peel chain ending at a mutable-loan type is a `StructAtD` image of ANY value, unless it
    crosses a reserved-loan layer. (Round m496I.) -/
theorem BC.Ty.TPeel_m404B.toSADAny_m496I {N : Value} :
    ∀ {X : BC.Ty} {a : Option BC.LftVar} {τ' : BC.Ty}, BC.Ty.TPeel_m404B X (.mutLoan a τ') →
      Value.StructAtD D true N X [] (.mutLoan a τ') ∨
      ∃ (a₀ b₀ : Option BC.LftVar) (p c f : BC.Ty), BC.Ty.TPeel_m404B X (.resLoan a₀ p c b₀ f)
  | _, _, _, .refl => .inl .nil
  | _, _, _, .mutLoan h => (BC.Ty.TPeel_m404B.toSADAny_m496I h).imp (fun h' => .tyMutLoan rfl h')
      fun ⟨a₀, b₀, p, c, f, h'⟩ => ⟨a₀, b₀, p, c, f, .mutLoan h'⟩
  | _, _, _, .shrLoan h => (BC.Ty.TPeel_m404B.toSADAny_m496I h).imp (fun h' => .tyShrLoan rfl h')
      fun ⟨a₀, b₀, p, c, f, h'⟩ => ⟨a₀, b₀, p, c, f, .shrLoan h'⟩
  | _, _, _, .resLoan (a := a₀) (b := b₀) (p := p) (c := c) (f := f) _ =>
      .inr ⟨a₀, b₀, p, c, f, .refl⟩
  | _, _, _, .resBorrow h => by cases h

/-- The descent's intact image at a mutable-loan type is exact, or carries a reserved type.
    (Round m496I.) -/
theorem WDImgI_m469B.exactAny_m496I {v N : Value} {t : BC.Ty} {P : PathElems}
    {a : Option BC.LftVar} {τ' : BC.Ty} (h : WDImgI_m469B D v t P (.mutLoan a τ'))
    (hrN : Read v P N) :
    Value.StructAtD D true v t P (.mutLoan a τ') ∨ Value.ResTyImg_m469B D v t P := by
  obtain ⟨h0, h1⟩ := h
  by_cases hP : P = []
  · subst hP
    cases Read.det hrN (.base rfl rfl)
    rcases BC.Ty.TPeel_m404B.toSADAny_m496I (D := D) (N := v) (h0 rfl) with h' | ⟨a₀, b₀, p, c, f, h'⟩
    · exact .inl h'
    · exact .inr ⟨[], [], _, rfl, ⟨fun _ => h', fun h => absurd rfl h⟩, trivial⟩
  · obtain ⟨X, hX, hp⟩ := h1 hP
    rcases BC.Ty.TPeel_m404B.toSADAny_m496I (D := D) (N := N) hp with h' | ⟨a₀, b₀, p, c, f, h'⟩
    · refine .inl (hX.endExt_m404B (fun N' hN' => ?_) fun A hA => ?_)
      · cases Read.det hN' hrN
        exact h'
      · subst hA
        cases hp.of_bot_m404B
    · exact .inr ⟨P, [], _, by simp, ⟨fun h => absurd h hP, fun _ => ⟨X, hX, h'⟩⟩, trivial⟩

/-- A non-dead optional lifetime is a live lifetime. (Round m496I.) -/
theorem live_of_not_dead_m496I {Γ : BC.LftCtx} {a : Option Lifetime} (h : ¬ BC.LftDead Γ a) :
    ∃ ρ, a = some ρ ∧ BC.LftLive Γ ρ := by
  cases a with
  | none => exact absurd (.emptyDead rfl) h
  | some ρ =>
      refine ⟨ρ, rfl, ?_⟩
      by_contra hn
      exact h (.dead rfl hn)

/-- **VML-AT-RES** (round m496I): an AD-1 stop (`ArlEscAt_m469B`: RightForget at a live lifetime AT
    the reservation, intact image) is the self-typed VML's leaf data at the reservation
    (`RfLeafX_m404B`, with the descent's rebuild), or its image carries a reserved type
    (`Value.ResTyImg_m469B`). -/
theorem ArlEscAt_m469B.vmlAtRes_m496I {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    {P : PathElems} {A : BC.LftSet} {t : BC.Ty} (h : ArlEscAt_m469B D Δ Γ v P A t) :
    (∃ (N : Value) (A₁ : BC.LftSet) (ρ : Lifetime) (τ' : BC.Ty), Read v P N ∧
      BC.LftLive Γ ρ ∧ BC.Forgettable D Δ Γ A₁ true N.toBC ∧
      RfLeafX_m404B D Δ Γ v t P N A₁ (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') ∧
      ∀ x v', BC.SubtypeTF D Δ Γ A₁ x.toBC (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
        Write v P x v' → BC.SubtypeTF D Δ Γ A v'.toBC t) ∨
    Value.ResTyImg_m469B D v t P := by
  obtain ⟨N, A₁, a, τ', hrN, -, hreb, hnd, hk, hf, hI, -⟩ := h
  obtain ⟨ρ, rfl, hρ⟩ := live_of_not_dead_m496I hnd
  simp only [BC.LftVar.monadLift_eq_ofOpt] at hreb hI
  rcases hI.exactAny_m496I hrN with hS | hR
  · exact .inl ⟨N, A₁, ρ, τ', hrN, hρ, hf,
      ⟨ρ, τ', A₁, hρ, hS, BC.SubtypeTF.selfRecheck_fwv hk hf, fun _ h => h⟩, hreb⟩
  · exact .inr hR

/-- An intact image extends along a peel of its target. (Round m497B.) -/
theorem WDImgI_m469B.peel_m497B {v : Value} {t : BC.Ty} {P : PathElems} {t' t'' : BC.Ty}
    (h : WDImgI_m469B D v t P t') (hp : BC.Ty.TPeel_m404B t' t'') : WDImgI_m469B D v t P t'' := by
  refine ⟨fun hP => (h.1 hP).trans_m404B hp, fun hP => ?_⟩
  obtain ⟨X, hX, hX'⟩ := h.2 hP
  exact ⟨X, hX, hX'.trans_m404B hp⟩

/-- **A live mutable-loan layer under an intact image is exact, or the image carries a reserved
    type** (round m497B, P5c / RF-a; `WDImgI_m469B.exactAny_m496I` after the layer's peel): the
    realization leaf `RfLeaf_m404B` of the field's descent is `RfLeafX_m404B` (the self-typed VML's
    data) unless `Value.ResTyImg_m469B`. -/
theorem RfLeaf_m404B.exactI_m497B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v N : Value} {t t' : BC.Ty}
    {P : PathElems} {A' : BC.LftSet} (h : RfLeaf_m404B D Δ Γ N A' t')
    (hi : WDImgI_m469B D v t P t') (hrN : Read v P N) :
    RfLeafX_m404B D Δ Γ v t P N A' t' ∨ Value.ResTyImg_m469B D v t P := by
  obtain ⟨ρ, τ'', A'', hρ, hp, hself, hreb⟩ := h
  rcases (hi.peel_m497B hp).exactAny_m496I hrN with hS | hR
  · exact .inl ⟨ρ, τ'', A'', hρ, hS, hself, hreb⟩
  · exact .inr hR

end BorrowCheck.LLBCA

end

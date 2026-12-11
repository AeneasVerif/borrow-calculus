module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PendingQ
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CyclicConvert
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RBCyclicBelow

/-!
# The pending run carry for F-a1: the step-specific twins (round m33)

The twins, with pending live forms (`Call.Env.CallerKillStepsQ`), of the cyclic-set and cyclic
conversion carries and of the ReservedBorrow-Cyclic `RL(false)` live forms; and the passage from
the pending container clauses of a give-back's landed value (`Env.CallerKillStepsBelowP`, any
viewed subject pending) to the live-viewed-only ones (`Env.CallerKillStepsBelowQ`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **Up to the sets of the cyclic values**, with pending live forms. -/
theorem Env.CallerKillStepsQ.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {F : Finset Lifetime} {Θ : BC.LftCtx} {Ω Ω' : Env} {Pd : Path → Prop}
    (h : Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.CallerKillStepsQ D Δ Γ F Θ Pd Ω' := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀ := by
    refine hfold.imp_right fun hn hi => hn (Env.InsideFoldedHiding.of_prefixReads'
      (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_) hi)
    obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq
    cases x with
    | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
        obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hex
        exact ⟨Q, e, S, τs, υs', hP, hx⟩
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadMutBorrow _ _ _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadShrBorrow _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | _ => simp [Value.eraseCyclicSets] at hex
  obtain ⟨hn, hs⟩ := h π_b ℓ α₀ α τ_p_0 τ_p u hv
    (fun hvis => hnv ((heq.visiblePath_iff π_b).mp hvis))
    ((heq.outsideCurFrame_iff π_b).mpr hout) hF hfr hfold₀
  have hnh : Ω'.InsideFoldedNotHiding π_b α₀ → Ω.InsideFoldedNotHiding π_b α₀ := by
    rintro ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩
    obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq.symm
    cases x with
    | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
        obtain ⟨rfl, rfl, rfl, rfl, rfl, hυs, rfl, rfl, rfl⟩ := hex
        rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at hυs
        have hk := congrArg (fun l => l[k]?) hυs
        simp only [List.getElem?_map, hυ, Option.map_some] at hk
        obtain ⟨υ', hυ', he'⟩ := Option.map_eq_some_iff.mp hk.symm
        refine ⟨ρ, k, S, T, n, αs, τs, υs', ηs, ζ, φ, υ', hpos, hQ,
          (heq.visiblePathUpToFolded_iff ρ).mpr hvf, hx, hη, hυ', ?_⟩
        rw [← Value.visibleAlong_eraseCyclicSets, he', Value.visibleAlong_eraseCyclicSets]
        exact hvυ
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadMutBorrow _ _ _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadShrBorrow _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | _ => simp [Value.eraseCyclicSets] at hex
  exact ⟨fun hα => (hn (hα.imp_right hnh)).imp (fun h' => h'.of_eraseCyclicSets hu.symm) id,
    fun hα => (hs hα).of_eraseCyclicSets hu.symm⟩


/-- **The pending clauses below a cyclic conversion at an invisible site**: below it no subject
    is IFNH, so only dead-viewed subjects ask the live form, never pending at the source. -/
theorem Env.CallerKillStepsBelowQ.of_cyclicConvert {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {E E' : Env} {π : Path}
    {o v_c v'_c lo ln : Value} {L : PathElems} {ℓc : LoanId} {Αc : BC.LftSet}
    {β : Option Lifetime} {τ₀ τ₁ τ₂ τ₃ : BC.Ty} {Pd Pd' : Path → Prop}
    (hpre : Env.KillStepsOutsideQ D Δ Γ F X Pd E)
    (hr : EnvRead E π o) (hw : EnvWrite E π (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) E')
    (hnv : E.OutsideCurFrame π → ∀ S, ¬ E.VisiblePath (π ++ (PathElem.deref :: S))) (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L lo) (hwl : Write v_c L ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Γ.extend X []) Α ln.toBC lo.toBC)
    (hvw : Env.VariantsWf D Δ E) :
    Env.CallerKillStepsBelowQ D Δ Γ F X Pd' E' π := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx _ hout hF hfr hfold
  obtain ⟨S₁, w₀, hx₀, hout₀, hle, hIFH, hIFNH⟩ :=
    EnvWrite.cyclicConvert_back hr hw hnv ho hoadt hrl hwl hlo hln hloadt hsub hvw hx
  obtain ⟨hlive, hkill⟩ := hpre _ ℓ α₀ α τ_p_0 τ_p w₀ hx₀ (hout₀ hout).1 (hout₀ hout).2 hF hfr
    (hfold.imp_right fun hn hi => hn (hIFH α₀ hi))
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have hα : α = none := ha.resolve_right fun hi => hIFNH α₀ hi
    rcases hlive (.inl hα) with h₀ | ⟨hne, -⟩
    · refine .inl ?_
      unfold HasType at h₀ ⊢
      exact (hle ∅).trans h₀
    · exact absurd hα hne
  · have h₀ := hkill ha
    unfold HasType at h₀ ⊢
    exact ((hle ∅).mono (BC.Ctx.Le.kill_self _ _)).trans h₀

/-- **The pending carry across a cyclic conversion** (`Env.KillStepsCarry.cyclicConvert`). -/
theorem Env.KillStepsCarryQ.cyclicConvert {L Φ : Nat → Finset Lifetime} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {o v_c v'_c lo ln : Value} {L₀ : PathElems} {ℓc : LoanId}
    {Αc : BC.LftSet} {β : Option Lifetime} {τ₀ τ₁ τ₂ τ₃ : BC.Ty} {Pd Pd' : Nat → Path → Prop}
    (hPd : ∀ k ρ, Pd k ρ → Pd' k ρ) (hr : EnvRead Ω π o) (hw : EnvWrite Ω π (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) Ω')
    (hsubW : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α
      (Value.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c).toBC o.toBC)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hnv : ∀ k (π' : Path), π'.pos + Env.outOffset k Ω = π.pos → π'.projs = π.projs →
      (Env.outFrames^[k] Ω).OutsideCurFrame π' →
        ∀ S, ¬ (Env.outFrames^[k] Ω).VisiblePath (π' ++ (PathElem.deref :: S)))
    (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L₀ lo) (hwl : Write v_c L₀ ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α ln.toBC lo.toBC)
    (hvw : Env.VariantsWf D Δ Ω) :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ Ω' Pd Pd' := fun k _ _ hk => by
  refine Env.KillStepsOutsideQ.ofRun hK (Env.CallerKillStepsQ.iterate_write k hr hw
    (fun Α => (hsubW Α).mono (Env.hctx_thaw_le_run Ξ Ω)) (.inl hvw) (fun π' hp hq _ => ?_)
    (hk.toRun.mono_pd (hPd k)))
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k hp hq
  exact Env.CallerKillStepsBelowQ.of_cyclicConvert hk.toRun hr' hw' (hnv k π' hp hq) ho hoadt
    hrl hwl hlo hln hloadt (fun Α => (hsub Α).mono (Env.hctx_thaw_le_run Ξ Ω))
    (Env.VariantsWf.iterate_outFrames hvw k)

/-- **The live forms below a ReservedBorrow-Cyclic write of an `RL(false)`**, from a pending
    source (only its dead-viewed clauses are used, never pending). -/
theorem Env.ContainerLive.rbCyclic_tuQ {Ξ : BC.LftCtx} {F : Finset Lifetime} {Ω E E' : Env}
    {π' : Path} {rl nv c v_c v'_c x y : Value} {Lc Pi_b : PathElems} {Pd : Path → Prop}
    (h : Env.RBCyclicShape E E' π' rl nv c v_c v'_c x y Lc Pi_b) (hrl : rl.OpaqueRB)
    (hsrc : Env.CallerKillStepsQ D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) Pd E) :
    Env.ContainerLive D Δ (Env.hctx Ξ Ω) F Ω.hidden (fun _ => False) E' π' := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx hnv hout hF _ _ hIF
  obtain ⟨T, w₀, rfl, hr₀, hbc⟩ := h.back hx
  cases α with
  | some a =>
      rcases hIF with hIF | hIF
      · cases hIF
      · have hc : EnvRead E' ⟨π'.pos, π'.projs ++ Lc⟩ c :=
          EnvRead.append h.write.read_written h.cyc
        have hp : π' ++ (Lc ++ .loan :: T) = ⟨π'.pos, (π'.projs ++ Lc) ++ .loan :: T⟩ := by
          show (⟨π'.pos, π'.projs ++ (Lc ++ .loan :: T)⟩ : Path) = _
          rw [List.append_assoc]
        rw [hp] at hIF
        exact absurd hIF (Env.OpaqueRB.not_insideFoldedNotHiding hc h.cycOpaque .loan T α₀)
  | none =>
      have hrl' : EnvRead E ⟨π'.pos, π'.projs⟩ rl := h.src
      have hnv₀ : ¬ E.VisiblePath ⟨π'.pos, π'.projs ++ .loan :: T⟩ := by
        rintro ⟨y', v, hb, hv⟩
        obtain ⟨b₀, root, hb₀, hrr⟩ := EnvRead.iff_bindings.mp hrl'
        simp only at hb hb₀ hv hrr
        rw [hb₀, Option.some.injEq] at hb
        obtain ⟨-, rfl⟩ := Prod.mk.inj hb
        exact hrl.not_visibleAlong hrr .loan T hv
      have hout₀ : E.OutsideCurFrame ⟨π'.pos, π'.projs ++ .loan :: T⟩ := by
        have hw := h.write
        cases hw with
        | base _ _ hΩ =>
            subst hΩ
            unfold Env.OutsideCurFrame at hout ⊢
            rw [Env.curFrame_bindings_length_update] at hout
            exact hout
      have ht := (((hsrc _ ℓ α₀ none τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hF (Finset.notMem_empty _)
        (.inl rfl)).1 (.inl rfl))).resolve_right fun hh => hh.1 rfl
      have ht' := HasType.mono (Env.hctx_thaw_le_run Ξ Ω) ht
      refine .inl ?_
      unfold HasType at ht' ⊢
      rw [hbc]
      exact ht'

/-- **The pending container clauses whose pending subjects have views** are live-viewed-only
    pending clauses. -/
theorem Env.CallerKillStepsBelowQ.of_P {Γ : BC.LftCtx} {F : Finset Lifetime} {X : List Lifetime}
    {Pd Pd' : Path → Prop} {E : Env} {π : Path} (h : Env.CallerKillStepsBelowP D Δ Γ F X Pd E π)
    (hPd : ∀ q, Pd q → (∃ (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead E q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) ∧ Pd' q) :
    Env.CallerKillStepsBelowQ D Δ Γ F X Pd' E π := by
  intro S ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨h₁, h₂⟩ := h S ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  refine ⟨fun hc => (h₁ hc).imp_right fun hp => ?_, h₂⟩
  obtain ⟨⟨ℓ', α₀', a, p₀, p, w', hr'⟩, hp'⟩ := hPd _ hp
  have he := EnvRead.det hr hr'
  simp only [Value.mutBorrow.injEq] at he
  obtain ⟨-, -, rfl, -⟩ := he
  exact ⟨Option.some_ne_none a, hp'⟩

end BorrowCheck.LLBCA.Call

end

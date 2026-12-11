module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19ViewKS395
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.G19Route
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepBlocked
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact88

/-!
# E1 at the CallPtr `End {γ}` for the borrows with a view (round m395A)

`reports/bc3-wA-m395.md`. A G19-L subject of E1 (`ReorgEnd.G19Entry_m388A`) in a named binding of
the caller's frame after the call, with a view `some a`: its initial lifetime `α₀` is hidden and
reached from `γ` only; the view is below `α₀`, so it is hidden, or (passing the live anchor of
`α₀`'s chain, which is `γ`) it is `γ` itself — no constraint of `Γ.freshBelow γ ∪ hidden(Ωr)` has
`γ` on its longer side (`Env.lftLe_freshBelow_m395A`). Visible subjects are excluded by
`hidden_pinned` through the call (`Env.VisibleHiddenProt`), subjects below a forgettability source
are closed by K1, and the others lie below a typed container at a visible path, where the
depth-0 view kill-steps of the call (`Call.CallerViewKS_m395A` at `F = {γ}`) give the kill-step at
the view (`Call.g19SomeView_m395A`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Below `γ` in `Γ.freshBelow γ ∪ hidden(Ω)`, only `γ` and the dead lifetimes**: `γ` is fresh
    for `Γ` and not hidden, so no constraint of the context has `γ` on its longer side. -/
theorem Env.lftLe_freshBelow_m395A {Γ : BC.LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live)
    {Ω : Env} (hγh : γ ∉ Ω.hidden) {a : Option Lifetime}
    (h : BC.LftLe (Env.hctx (Γ.freshBelow γ) Ω) a (some γ)) :
    a = some γ ∨ BC.LftDead (Env.hctx (Γ.freshBelow γ) Ω) a := by
  rcases lftLe_last_cases_m88B h with heq | hd | ⟨ζ, β', hβ, hc, -⟩
  · exact .inl heq
  · exact .inr hd
  · obtain rfl : γ = β' := Option.some.inj hβ
    exfalso
    rcases Env.mem_hctx_constraints.mp hc with hc | ⟨ha, -⟩
    · rcases Finset.mem_union.mp hc with hc | hc
      · exact hγ (Γ.liveValid _ hc).2
      · obtain ⟨l, hl, hle⟩ := Finset.mem_image.mp hc
        simp only [BC.LftConstraint.mk.injEq] at hle
        exact hγ (hle.2 ▸ hl)
    · exact hγh (Env.mem_hidden_of_mem_anchors ha)

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- A well-formed typed container blocking a child `toBC` does not convert is a content container
    (copy of the private `Value.IsTypedContainer.isContentContainer_of_blocked` of `CallPtr.lean`).
    Well-formedness excludes a set of variants whose actual constructor has no entry, which blocks
    its fields without being a content container. -/
theorem Value.IsTypedContainer.isContentContainer_of_blocked_m395A {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {y c : Value}
    {e : PathElem} (h : y.IsTypedContainer) (hc : y.childAt e = some c)
    (hv : y.visibleChildAt e = none) (hwfy : ∃ Α, y.WellFormed D Δ Γ Α true) :
    y.IsContentContainer := by
  cases y with
  | variants T n τs vs V =>
      obtain ⟨Α, hw⟩ := hwfy
      have hn : n < V.length := hw.variants_lt_length_ksb
      simp only [Value.IsTypedContainer] at h
      omega
  | adt T n cons =>
      cases cons with
      | false => trivial
      | true => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.childAt, Value.visibleChildAt]
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => trivial
  | _ => simp [Value.IsTypedContainer] at h

/-- **E1 at a named binding of the caller's frame, for a borrow with a view** (round m395A): given
    the container facts at the binding for the views `{γ}` and the hidden views of the borrows
    reached from `γ` (`hcont`, from `Call.CallerViewKS_m395A` at `F = {γ}`, off the entry covers),
    every mutable borrow of the binding, off the entry covers, whose hidden initial lifetime is
    reached from `γ` and unprotected in `Γ`, has its kill-step at its view `some a` in
    `Γ ∪ hidden(Ωr)`. -/
theorem g19SomeView_m395A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx} {γ : Lifetime}
    {Ωr : Env} {x : String} {u' : Value} {pos : Nat} (hγΓ : γ ∉ Γ.live)
    (hwf : Env.WellFormed D Δ (Γ.freshBelow γ) Ωr false)
    (hhw : Env.HiddenWf (Γ.freshBelow γ) Ωr)
    (hle : BC.Ctx.Le (Env.hctx (Γ.freshBelow γ) Ωr) (Env.hctx Γ Ωr))
    (hVHP : Env.VisibleHiddenProt Γ Ωr)
    (hget : Ωr.curFrame.bindings[pos]? = some (.named x, u'))
    (hval : u'.AllValidLifetimes ((Γ.freshBelow γ).extend Ωr.hidden []))
    (hvar : ∀ {P : PathElems} {name : String} {w : Value}, Read u' P (.var name w) → w.Frozen Γ₀)
    (hfz : Γ₀.frozen ⊆ Γ.live)
    (hcont : ∀ {Q₀ : PathElems} {e : PathElem} {R : PathElems} {y d : Value},
      u'.VisibleAlong Q₀ → Read u' Q₀ y → y.IsContentContainer → y.childAt e = some d →
      ¬ ReorgEnd.EntryCovered_m380A D Δ (Γ.freshBelow γ) {γ} Ωr ⟨pos, Q₀ ++ e :: R⟩ →
      ∀ ℓ α₀ a τ_p_0 τ_p w, Read d R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (a ∈ ({γ} : Finset Lifetime) ∨ (α₀ ∈ Ωr.reach {γ} ∧ a ∈ Ωr.hidden)) →
      HasType D Δ ((Env.hctx (Γ.freshBelow γ) Ωr).killOpt (some a)) ∅ w τ_p) :
    ∀ {P : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      Read u' P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ¬ ReorgEnd.EntryCovered_m380A D Δ (Γ.freshBelow γ) {γ} Ωr ⟨pos, P⟩ →
      α₀ ∈ Ωr.hidden → α₀ ∈ Ωr.reach {γ} → α₀ ∉ Env.prot Γ Ωr →
      HasType D Δ ((Env.hctx Γ Ωr).killOpt (some a)) ∅ w τ_p := by
  intro P ℓ α₀ a τ_p_0 τ_p w hr hnce hh hγr hnp
  have hD : D.WellFormed := hwf.declsWf
  have hlt : pos < Ωr.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hgetR : Ωr.bindings[pos]? = some (.named x, u') := by
    rw [← Env.curFrame_bindings_getElem? hlt]
    exact hget
  have hmem : (BC.Binder.named x, u') ∈ Ωr.curFrame.bindings := List.mem_of_getElem? hget
  have hl : Ωr.lookup pos = some u' := by simp [Env.lookup, hgetR]
  have hγh : γ ∉ Ωr.hidden := fun hγ => hhw.not_live γ hγ (Finset.mem_insert_self _ _)
  /- the view is live in `Γ.freshBelow γ ∪ hidden(Ωr)` -/
  have hnd : ∀ {b : Lifetime}, BC.LftDead (Env.hctx (Γ.freshBelow γ) Ωr) (some b) → b ≠ a := by
    intro b hd hba
    subst hba
    have hv := (hval.read hr).2.1
    rcases hv with hv | hv
    · cases hv
    · have hl' : b ∈ (Env.hctx (Γ.freshBelow γ) Ωr).live := (Env.hctx_live_iff _ _ b).2 hv
      exact hd.not_live hl'
  /- the view classification: hidden, or `γ` -/
  have hcls : a ∈ ({γ} : Finset Lifetime) ∨ (α₀ ∈ Ωr.reach {γ} ∧ a ∈ Ωr.hidden) := by
    by_cases ha : a ∈ Ωr.hidden
    · exact .inr ⟨hγr, ha⟩
    · left
      have hvl := hwf.viewLe_m88B (EnvRead.base (π := ⟨pos, P⟩) hl hr)
      rcases Env.hctx_lftLe_nonHidden_g19 hhw.2.1 hvl a rfl ha with hd | ⟨y, hy, hyh, -⟩ |
          ⟨ζ, hζ, -, hle', η, hη, ht⟩
      · exact absurd rfl (hnd hd)
      · cases hy
        exact absurd hh hyh
      · cases hη
        rcases Finset.mem_insert.mp hζ with rfl | hζ
        · rcases Env.lftLe_freshBelow_m395A hγΓ hγh hle' with heq | hd
          · cases heq
            exact Finset.mem_singleton_self _
          · exact absurd rfl (hnd hd)
        · exact absurd (Env.mem_reach.mpr ⟨ζ, hζ, ht⟩) hnp
  by_cases hsrc : u'.SourceOnPath_m369I P
  · exact HasType.mono (hle.kill (some a)) (Env.killForm_sourceOnPath_m369I hwf hgetR hsrc hr)
  rcases Read.visibleAlong_cover' hr with hvis | ⟨Q₀, e, R, y, d, rfl, hQv, hy, hyd, hyv, hdR⟩
  · exact absurd (hVHP x u' P ℓ α₀ (some a) τ_p_0 τ_p w hmem hvis hr hh) hnp
  have hfe : y.forgetSourceAt e = none := by
    cases hc : y.forgetSourceAt e with
    | none => rfl
    | some c => exact absurd ⟨Q₀, e, R, y, c, rfl, hy, hc⟩ hsrc
  rcases Value.visibleBlocked_cases hyd hyv with ⟨name, rfl⟩ | htc |
      ⟨α₀', α', τ_f, τs, rfl⟩ | ⟨ℓ', α₀', α', τ_p', vis, β₀, β, τ_f, τs, rfl⟩ |
      ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ | ⟨τ, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exfalso
    have hfr := (hvar hy).read hdR
    exact hhw.not_live α₀ hh (Finset.mem_insert_of_mem (hfz hfr.1))
  · exact HasType.mono (hle.kill (some a))
      (hcont hQv hy (Value.IsTypedContainer.isContentContainer_of_blocked_m395A htc hyd hyv
          (hwf.readValue_hctx (EnvRead.base (π := ⟨pos, Q₀⟩) hl hy))) hyd
        hnce ℓ α₀ a τ_p_0 τ_p w hdR hcls)
  · cases e with
    | loan => simp [Value.forgetSourceAt] at hfe
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | loan => simp [Value.forgetSourceAt] at hfe
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | loan => simp [Value.forgetSourceAt] at hfe
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | bot => simp [Value.forgetSourceAt] at hfe
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | bot => simp [Value.forgetSourceAt] at hfe
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | bot => simp [Value.forgetSourceAt] at hfe
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyd

end BorrowCheck.LLBCA.Call

end

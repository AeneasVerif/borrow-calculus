module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19ViewCallPtr395
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19LiveEntry401

/-!
# E1 at the CallPtr `End {γ}` for the borrows with no view (round m401B, route O)

`reports/bc3-wB-m401.md`, design `reports/bc3-wI-m397.md` cp. 4. A G19-L subject of E1
(`ReorgEnd.G19Entry_m388A`) in a named binding of the caller's frame after the call, with no view:
its initial lifetime `α₀` is hidden and not protected in `Γ` (the caller's context, `γ` ended).
Visible subjects are excluded by `hidden_pinned` through the call (`Env.VisibleHiddenProt`),
subjects below a forgettability source are closed by K1, `var` payloads are frozen, and the others
lie below a typed container at a visible path, where the depth-0 view-less live forms of the call
(`Call.CallerLiveForms_m401` at `G = {γ}`) give the live form or an escape into
`Γ.live ∪ reach(Γ.live) = prot(Γ)`, which the subject excludes (`Call.g19NoneView_m401`, the
twin of `Call.g19SomeView_m395A`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- **E1 at a named binding of the caller's frame, for a borrow with no view** (round m401B): given
    the container facts at the binding for the escape set `Γ.live` (`hcont`, from
    `Call.CallerLiveForms_m401` at `G = {γ}`, off the entry covers), every view-less mutable borrow
    of the binding, off the entry covers and off the folded values hiding its chain, whose hidden
    initial lifetime is unprotected in `Γ`, has its live form in `Γ ∪ hidden(Ωr)`. -/
theorem g19NoneView_m401 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx} {γ : Lifetime}
    {Ωr : Env} {x : String} {u' : Value} {pos : Nat}
    (hwf : Env.WellFormed D Δ (Γ.freshBelow γ) Ωr false)
    (hhw : Env.HiddenWf (Γ.freshBelow γ) Ωr)
    (hle : BC.Ctx.Le (Env.hctx (Γ.freshBelow γ) Ωr) (Env.hctx Γ Ωr))
    (hVHP : Env.VisibleHiddenProt Γ Ωr)
    (hget : Ωr.curFrame.bindings[pos]? = some (.named x, u'))
    (hvar : ∀ {P : PathElems} {name : String} {w : Value}, Read u' P (.var name w) → w.Frozen Γ₀)
    (hfz : Γ₀.frozen ⊆ Γ.live)
    (hcont : ∀ {Q₀ : PathElems} {e : PathElem} {R : PathElems} {y d : Value},
      u'.VisibleAlong Q₀ → Read u' Q₀ y → y.IsContentContainer → y.childAt e = some d →
      ¬ ReorgEnd.EntryCovered_m380A D Δ (Γ.freshBelow γ) {γ} Ωr ⟨pos, Q₀ ++ e :: R⟩ →
      ∀ ℓ α₀ τ_p_0 τ_p w, Read d R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ y.InsideFoldedHidingIn α₀ (Env.chain Ωr α₀) (e :: R) → α₀ ∈ Ωr.hidden →
      HasType D Δ (Env.hctx (Γ.freshBelow γ) Ωr) ∅ w τ_p ∨
        α₀ ∈ ((Γ.freshBelow γ).live \ {γ}) ∪ Ωr.reach ((Γ.freshBelow γ).live \ {γ})) :
    ∀ {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      Read u' P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ ReorgEnd.EntryCovered_m380A D Δ (Γ.freshBelow γ) {γ} Ωr ⟨pos, P⟩ →
      α₀ ∈ Ωr.hidden → α₀ ∉ Env.prot Γ Ωr → ¬ Ωr.InsideFoldedHidingChain ⟨pos, P⟩ α₀ →
      HasType D Δ (Env.hctx Γ Ωr) ∅ w τ_p := by
  intro P ℓ α₀ τ_p_0 τ_p w hr hnce hh hnp hifc
  have hlt : pos < Ωr.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hgetR : Ωr.bindings[pos]? = some (.named x, u') := by
    rw [← Env.curFrame_bindings_getElem? hlt]
    exact hget
  have hmem : (BC.Binder.named x, u') ∈ Ωr.curFrame.bindings := List.mem_of_getElem? hget
  by_cases hsrc : u'.SourceOnPath_m369I P
  · exact HasType.mono hle (Env.killForm_sourceOnPath_m369I hwf hgetR hsrc hr)
  rcases Read.visibleAlong_cover' hr with hvis | ⟨Q₀, e, R, y, d, rfl, hQv, hy, hyd, hyv, hdR⟩
  · exact absurd (hVHP x u' P ℓ α₀ none τ_p_0 τ_p w hmem hvis hr hh) hnp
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
  · have hnh : ¬ y.InsideFoldedHidingIn α₀ (Env.chain Ωr α₀) (e :: R) := fun hi =>
      hifc (Env.insideFoldedHidingChain_iff_value.mpr
        ⟨_, u', hgetR, (Value.InsideFoldedHidingIn.append_iff hy hQv).mpr hi⟩)
    have hl : Ωr.lookup pos = some u' := by simp [Env.lookup, hgetR]
    rcases hcont hQv hy (Value.IsTypedContainer.isContentContainer_of_blocked_m395A htc hyd hyv
          (hwf.readValue_hctx (EnvRead.base (π := ⟨pos, Q₀⟩) hl hy)))
        hyd hnce ℓ α₀ τ_p_0 τ_p w hdR hnh hh with hk | hesc
    · exact HasType.mono hle hk
    · refine absurd hesc fun hesc => Env.outerFormsF_noEscape_m401 (Θ := Γ) (fun a ha => ?_)
        (fun hl => hhw.not_live α₀ hh (Finset.mem_insert_of_mem hl)) hnp hesc
      obtain ⟨ha₁, ha₂⟩ := Finset.mem_sdiff.mp ha
      rcases Finset.mem_insert.mp ha₁ with rfl | ha₁
      · exact absurd (Finset.mem_singleton_self _) ha₂
      · exact ha₁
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

module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DeadGood403
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigForget390

/-!
# A forgettable cover of a walk trigger, pushed down to the trigger (round m426B)

`reports/bc3-wB-m426.md`. The RC-carry of `reports/bc3-wI-m405.md` (round 5) gives, at a trigger
`M = MB(ℓ, α₀, some a, τ_p_0, τ_p, w)` failing (R), a node above it (or `M` itself) whose BC view is
forgettable. The walk's dispatch takes the dead-node class at a forgettable `M`
(`Env.progress_trigDeadForg_m426B`, `Cleanup/PostWalkKit.lean`). These lemmas push a cover down to
`M`'s BC view `&a mut (τ_p | w)` at the empty index, outside:

* `Env.trigForg_of_structCover_m426B` — a cover `d` above `M` on a structural path (FORG-INV,
  `BC.Forgettable.inv_m396B`, gives the content forgettable inside; DP-CH, `Env.trigKillView_m396B`,
  the kill-step at the view; Forgettable-MutableBorrow);
* `Env.trigForg_of_foldCover_m426B` — a cover at the fold whose field holds `M` structurally at a dead
  node of the field type (FORG-INV's ADT half, `BC.Forgettable.adtField_m396B`, to the field type,
  then the field typing at `M`: congruence gives the content below the node's current, Dead-Right
  gives `M` forgettable directly), or else a Dead-Right crossing strictly above `M` (the tied class).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **A forgettable node above a trigger on a structural path makes the trigger forgettable**
    (round m426B): with DP-CH's kill-step at the view (pre-wrap FKS and F‴ₕ) and FORG-INV's content
    forgettability (the node `d`, read structurally down to `M`), Forgettable-MutableBorrow gives
    `M`'s view forgettable at the empty index, outside. -/
theorem Env.trigForg_of_structCover_m426B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {π : Path}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hD : D.WellFormed)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π)
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) (hch : ¬ Ω.InsideFoldedHidingChain π α₀)
    {d : Value} {R : PathElems} (hs : d.StructAlong R)
    (hdR : Read d R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hwd : d.toBC.WellFormed D Δ.toBC) {Α : BC.LftSet} {ins : Bool}
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α ins d.toBC) :
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC := by
  have hst := Read.structAt_toBC hdR hs
  simp only [Value.toBC] at hst ⊢
  have hw : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a) ∅) true w.toBC :=
    BC.Forgettable.inv_m396B hD hwd hf hst (.reflOld rfl)
  exact .mutBorrow rfl (Env.trigKillView_m396B hfks hfv hr hnv hα hch) hw

/-- **A forgettable fold above a dead-node trigger makes the trigger forgettable, or the field's
    typing crosses a Dead-Right strictly above it** (round m426B): the fold `T⟨αs, τs⟩` is
    forgettable, so is its field type `F` (FORG-INV, ADT half); `F` reads the dead `&β mut (P | C)`
    at `M`'s structural path `R` in the field `fv`, typed `fv ≤ F` at the empty index. The inversion
    of that typing along `R` reaches the node (a node judgement strictly above is impossible: `F` is
    structural down to `R`) or a Dead-Right crossing above `M`; at the node, Dead-Right makes `M`
    forgettable, and the congruence puts the content below `C`, so FORG-INV (path half) makes it
    forgettable inside and DP-CH's kill-step at the view gives `M`'s view forgettable. -/
theorem Env.trigForg_of_foldCover_m426B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {π : Path}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hD : D.WellFormed)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π)
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω) (hch : ¬ Ω.InsideFoldedHidingChain π α₀)
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Ty} {ηs : List Lifetime}
    {T_d : BC.TypeDecl} (hTd : D.HasTypeDecl T T_d) {k : Nat} {F : BC.Ty}
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F)
    {fv : Value} {R : PathElems} (hR : fv.StructAlong R)
    (hrM : Read fv R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hfw : fv.toBC.WellFormed D Δ.toBC)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ fv.toBC F)
    {β : Option Lifetime} {P C : BC.Ty}
    (hst : BC.Ty.StructAt F (PathElems.toBCS R) (.mutBorrow (BC.LftVar.ofOpt β) P C))
    (hwK : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    {Α : BC.LftSet} {ins : Bool}
    (hfK : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α ins (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs)) :
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false
        (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC ∨
      BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω) ∅ fv.toBC F (PathElems.toBCS R) := by
  /- the field type is forgettable (FORG-INV, ADT half) -/
  have hmem : F ∈ T_d.fieldTypesExists n ((αs.map BC.LftVar.ofOpt).map BC.LftVar.toFree?) τs
      (ηs.map some) := by
    rw [List.map_map]
    simp only [Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id']
    exact List.mem_of_getElem? hF
  have hfF := BC.Forgettable.adtField_m396B hD hwK hfK hTd n (ηs.map some) hmem
  /- the field's typing, inverted along `R` -/
  have hσM := Read.structAt_toBC hrM hR
  rcases BC.SubtypeTF.structPath_inv hσM hfw hsub with
    ⟨τu, hstu, hsubu, -⟩ | ⟨Q₁, e, Q₂, τ₂, hQe, hst₂, hnh⟩ | hdr
  · cases hstu.det hst
    rw [BC.Ty.alphaS_empty] at hsubu
    have hwF : F.WellFormed D Δ.toBC := (hsub.toSubtype.wf_fwd hD hfw)
    simp only [Value.toBC] at hsubu ⊢
    rcases SubtypeTF.mutBorrow_inv' (α := some a) (β := β) (τ_p := τ_p) (τ_c := w.toBC) (P := P)
        (C := C) (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hsubu) with
      ⟨-, hc, -⟩ | ⟨-, hfM, -⟩
    · left
      have hw : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
          (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a) ∅) true w.toBC :=
        BC.Forgettable.inv_m396B hD hwF hfF hst hc
      exact .mutBorrow (β := some a) rfl (Env.trigKillView_m396B hfks hfv hr hnv hα hch) hw
    · left
      simpa only [BC.LftVar.monadLift_eq_ofOpt] using hfM
  · rw [hQe] at hst
    exact absurd (hst.prefix_structHead hst₂) hnh
  · exact .inr hdr

end BorrowCheck.LLBCA

end

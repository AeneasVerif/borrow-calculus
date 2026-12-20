module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PdfPending

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)
open BorrowCheck.LLBCA.PinnedFormSteps (NestResidueG)

/-! # The state-local discharge of `pinned_dead_forms` with the mirrors composed (round 8)

`reports/bc3-hcs-design-v17.md` R27.27 §5 (round 8, w3). The state-local discharge
`Env.PinnedDeadForms.of_endable_stateLocal` (`PdfPending.lean`) leaves the residues of
`PinnedFormSteps.form_pinnedContent` (`PinnedResidue`: R-IMG-NEST, R-IMG-PATH, R-IMG-HID,
R-IMG-HDR). Here the named current-frame subjects go through
`PinnedFormSteps.form_pinnedContent_nestedG` instead (the mirrors composed from the root through the
nested PMB/CMB contents, `⊥`/VML/`RL(false)`/CRL nodes discharged by their WF `Forgettable`), so
the residue is the narrower `PinnedFormSteps.NestResidueG`. Since round 27 the composition runs at
valid lifetimes (`ko := false`, from the core invariant's `allLive`), so the `kill`, `rlLeft` and
`⊥`-header rows of the nested `ChainResidue`s are closed here as on the `dead_forms` path
(`Env.form_of_bcForgettable`). Proof-only; no rule, invariant or
theorem statement is changed. -/

/-- **The residue of the composed state-local discharge** for a subject at `π_b` of `Ω`: `π_b` lies
    in a named binding outside the current frame (R-PDF-OFFNAMED, outer half), or in a named
    current-frame binding `root` and falls into a `PinnedFormSteps.NestResidueG` at valid lifetimes
    (`ko = false`) of `root` along `π_b.projs` (its rows `arl`, `arlChain`, `fold`, `arb`, `chain`;
    in the nested `PinnedFormSteps.ChainResidue`s the rows `pathHdr`, `foldVia`, `fold`, `step`,
    `pinHdr`, `nest` — `kill` and `rlLeft` require `ko = true` and are closed at `ko = false`). -/
def Env.PdfStateNestResidue (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (π_b : Path) : Prop :=
  (Ω.OutsideCurFrame π_b ∧ ∃ x u, Ω.bindings[π_b.pos]? = some (BC.Binder.named x, u)) ∨
    ∃ (x : String) (root : Value), Ω.bindings[π_b.pos]? = some (BC.Binder.named x, root) ∧
      ¬ Ω.OutsideCurFrame π_b ∧ NestResidueG D Δ.toBC (Env.hctx Γ Ω) false Ω root π_b.projs

/-- The residue hypothesis of the composed state-local discharge: every subject of
    `pinned_dead_forms` at `(Γ, Ω)` falling into `Env.PdfStateNestResidue` has its form. -/
def Env.PdfStateNestResidues (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Env.PdfSubject Γ Ω π_b ℓ α₀ τ_p_0 τ_p w → Env.PdfStateNestResidue D Δ Γ Ω π_b →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- **`pinned_dead_forms` at a single state from BC's endability, mirrors composed** (round 8). As
    `Env.PinnedDeadForms.of_endable_stateLocal`, with the named current-frame subjects discharged by
    `PinnedFormSteps.form_pinnedContent_nestedG` at valid lifetimes (`var_frozen` gives the
    type-variable side condition, the core invariant's `allLive` the valid lifetimes), up to the
    narrower residues `Env.PdfStateNestResidue`. -/
theorem Env.PinnedDeadForms.of_endable_stateLocal_nested {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} (hcore : Env.CoreSimInvariant D Δ Γ [] Ω)
    (hvf : Env.VarPayloadsFrozen Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hE : BC.Env.Endable D Δ.toBC Γ Ω.toBC)
    (hres : Env.PdfStateNestResidues D Δ Γ Ω) : Env.PinnedDeadForms D Δ Γ Ω := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hp hh hn
  have hsub : Env.PdfSubject Γ Ω π_b ℓ α₀ τ_p_0 τ_p w := ⟨hr, hp, hh, hn⟩
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  cases b with
  | anon => exact hcore.anonDeadForm hvf hr (Nat.zero_le _) ⟨root, hb⟩
  | named x =>
      by_cases hout : Ω.OutsideCurFrame π_b
      · exact hres π_b ℓ α₀ τ_p_0 τ_p w hsub (.inl ⟨hout, x, root, hb⟩)
      · rcases PinnedFormSteps.form_pinnedContent_nestedG hcore.wellFormedAndLive.toWellFormed hhw
            (BC.Ctx.Le.refl _) (fun _ _ h => h) (ko := false) (fun _ => hcore.wellFormedAndLive.allLive) hE hb hout
            (hvf.deadMB_varFree (List.mem_of_getElem? hb) hrd) hp hr with hf | hnr
        · exact hf
        · exact hres π_b ℓ α₀ τ_p_0 τ_p w hsub (.inr ⟨x, root, hb, hout, hnr⟩)

end BorrowCheck.LLBCA

end

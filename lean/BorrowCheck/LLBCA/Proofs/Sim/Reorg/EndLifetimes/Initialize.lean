module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Monotonicity

@[expose] public section

open scoped Classical

namespace BorrowCheck.LLBCA

private theorem bindingsToBC_mem_named
    {bindings : List (TypedBinder × Value)}
    {x : String} {ty : BC.Value} {v : Value}
    (hmem : (⟨.named x, ty⟩, v) ∈ bindings) :
    (x, v.toBC) ∈ bindingsToBC bindings := by
  induction bindings with
  | nil =>
      simp at hmem
  | cons p bindings ih =>
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · simp [bindingsToBC]
      · obtain ⟨b, w⟩ := p
        cases b with
        | mk binder τ =>
            cases binder with
            | anon =>
                simpa [bindingsToBC] using ih hmem
            | named y =>
                change (x, v.toBC) ∈
                  (y, w.toBC) :: bindingsToBC bindings
                simp only [List.mem_cons]
                exact Or.inr (ih hmem)

/-- BC's endability of `Ω.toBC` carries back to LLBCα.

    BC sees the current frame only, and so does `endable(D, Δ, Γ, Α, Ω)`
    (`doc/Proofs/llbca.typ`, § Reorganizations), so the two match binding for
    binding. -/
private theorem Env.SimInvariant.endable_of_toBC {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha)
    (hall : BC.Endable D Δ.toBC Γ Alpha Ω.toBC) :
    Endable D Δ Γ Alpha Ω := by
  intro x ty v hp
  have hvalueEnd : v.toBC.Endable D Δ.toBC Γ Alpha :=
    hall (x, v.toBC) (bindingsToBC_mem_named hp)
  have hvalueWf := hwf.bindingsWf (⟨.named x, ty⟩, v)
    (Env.mem_bindings_of_mem_curFrame hp)
  exact Value.Endable.of_toBC
    (ToBC.total (Value.WellFormed.consIndexed _ hvalueWf))
    Set.Subset.rfl hvalueWf hgroup hvalueEnd

private theorem Env.WellFormed.mono {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {allowDead : Bool} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hTyFrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (hTyForget : ∀ {name : String} {inside : Bool},
      TyVarForget Δ name inside →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty
          Γ'.frozenOnly ∅ inside τ)
    (h : Env.WellFormed D Δ Γ Ω allowDead) :
    Env.WellFormed D Δ Γ' Ω allowDead := by
  refine
    { declsWf := h.declsWf
      tyVarsWf := h.tyVarsWf.withLifetimes hTyFrozen hTyForget
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      sbToSl := ?_ }
  · intro p hp
    exact (h.bindingsWf p hp).mono hΓΓ' hFrozenSubset hDeadBack
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hread
    exact ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hrel.mono hΓΓ'⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hread
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel.mono hΓΓ'⟩
  · intro π_l vis ℓ α τ_f τs hread
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, hty⟩ :=
      h.cmlToCmb hread
    exact ⟨π_b, β, τ_p, τ_c, v_c, hborrow, hty.mono hΓΓ'⟩
  · intro π_b ℓ β τ_p τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, hty⟩ :=
      h.cmbToCml hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan, hty.mono hΓΓ'⟩
  · intro π_b ℓ P α₀ τ₀ α τ hread
    obtain ⟨π_l, π', vis, β, v_l, v', hloan,
      hle, hpe, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, π', vis, β, v_l, v', hloan,
      hΓΓ'.lftLe hle, hpe.mono hΓΓ', hsub.mono hΓΓ'⟩
theorem Env.SimInvariant.toReorgInvariant {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.EndableLifetimeCtx Γ Alpha)
    (hall : BC.Endable D Δ.toBC Γ Alpha Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hfrozenSubset :
      Γ.frozen ⊆ (Γ.killSet Alpha).frozen := by
    rw [hgroup.killSet_frozen]
  have hallFrozen : ∀ {τ : BC.Value},
      τ.AllFrozen Γ → τ.AllFrozen (Γ.killSet Alpha) := by
    intro τ hτ
    have hopt : ∀ {β : Option Lifetime},
        BC.LftFrozenOpt Γ β →
        BC.LftFrozenOpt (Γ.killSet Alpha) β := by
      intro β hβ
      cases β with
      | none => exact hβ
      | some β => exact hfrozenSubset hβ
    induction τ using BC.Value.induct with
    | lit => simp only [BC.Value.AllFrozen]
    | var => simp only [BC.Value.AllFrozen]
    | tuple τs ihs =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        intro τ hmem
        exact ihs τ hmem (hτ τ hmem)
    | mutBorrow β τ_p τ_c ihp ihc =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, ihp hτ.2.1, ihc hτ.2.2⟩
    | shrBorrow β τ ih
    | mutLoan β τ ih
    | shrLoan β τ ih =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, ih hτ.2⟩
    | box τ ih =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ih hτ
    | adt T αs τs ihs =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨fun β hβ => hopt (hτ.1 β hβ),
          fun τ' hτ' => ihs τ' hτ' (hτ.2 τ' hτ')⟩
    | cons T n αs τs υs ihτ ihυ =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨fun β hβ => hopt (hτ.1 β hβ),
          fun τ' hτ' => ihτ τ' hτ' (hτ.2.1 τ' hτ'),
          fun υ hυ => ihυ υ hυ (hτ.2.2 υ hυ)⟩
    | bot => simp only [BC.Value.AllFrozen]
  have hfrozenCtx :
      BC.Ctx.Le Γ.frozenOnly (Γ.killSet Alpha).frozenOnly := by
    constructor
    · intro c hc
      have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftLe.assum (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
        ⟨hfrozenSubset hc.1, hfrozenSubset hc.2.1,
          (BC.Ctx.Le.killSet_self Γ Alpha).lftLe hc.2.2⟩)
    · intro β hβ
      exact BC.LftDead.mem (fun hlive => hβ (Finset.mem_filter.mp hlive).1)
  have hclosed : Env.ClosedCycles Ω := hinv.closedCycles
  exact ⟨hgroup,
    Env.SimInvariant.endable_of_toBC hwf hgroup hall,
    hwf.allLive,
    hinv.core.outerFrozen,
    ⟨Ω.toBC, rfl, hend⟩,
    /- `Env.ReorgInvariant` asks for the *permissive* mode: `ReorgEnd-SharedLoan`
       retargets a shared loan of a dead lifetime while preserving its
       visibility, so hidden dead shared loans exist transiently inside the
       phase. Entering it is exactly `Env.WellFormed.mono_allowDead`, and it has
       to be taken **before** the context weakening: `Γ.killSet Alpha` kills
       lifetimes, so the strict mode's "no dead shared loan" condition — which
       is anti-monotone in the context — does not survive the weakening, while
       at the permissive mode it is vacuous. -/
    Env.WellFormed.mono (BC.Ctx.Le.killSet_self Γ Alpha)
      hfrozenSubset
      (fun hmode => absurd hmode (by simp))
      (fun hlookup => hallFrozen (hwf.tyVarsWf.frozen hlookup))
      (fun hconstraint => by
        obtain ⟨τ, hlookup, hforget⟩ :=
          hwf.tyVarsWf.forget hconstraint
        exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩)
      hwf.toWellFormed.mono_allowDead,
    Env.AnonDroppable.mono
      (BC.Ctx.Le.killSet_self Γ Alpha) hinv.core.anonDroppable,
    /- **Phase entry: `Env.ClosedCycles` puts the pair in the same binding.**
       `closed_cycles(Ω)` produces a matching cyclic mutable borrow whose path,
       extended by `cycle`, is a prefix of the loan's; `Path.IsPrefix` requires
       equal binding positions, and UNICITY of cyclic mutable borrows identifies
       that borrow with the given one. Same position, a fortiori same frame. -/
    fun {π_l π_b _ _ _ _ _ _ _ _ _} hloan hborrow => by
      obtain ⟨π_b₀, _, _, _, _, hborrow₀, hprefix⟩ := hclosed hloan
      have hpath : π_b₀ = π_b :=
        hwf.toWellFormed.cmbUnique hborrow hborrow₀
      have hpos : π_b.pos = π_l.pos := hpath ▸ hprefix.1
      rw [hpos]⟩

end BorrowCheck.LLBCA

end

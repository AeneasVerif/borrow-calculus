import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.AllEndable
import BorrowCheck.LLBCA.Proofs.Sim.Monotonicity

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

theorem Env.SimInvariant.allEndable_of_toBC
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hall : BC.AllEndable Γ Alpha Ω.toBC) :
    AllEndable Γ Alpha Ω := by
  intro p hp
  cases p with
  | mk b v =>
      cases b with
      | mk binder ty =>
          cases binder with
          | named x =>
              have hvalueEnd :
                  v.toBC.AllEndable Γ Alpha :=
                hall (x, v.toBC)
                  (bindingsToBC_mem_named hp)
              exact Value.AllEndable.of_toBC
                (ToBC.total v) hvalueEnd
          | anon =>
              exact Value.AllEndable.hidden

private theorem Env.WellFormed.mono
    {Γ Δ : BC.LftCtx} {Ω : Env}
    (hΓΔ : BC.Ctx.Le Γ Δ)
    (h : Env.WellFormed Γ Ω) :
    Env.WellFormed Δ Ω := by
  refine
    { bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      mlUnique := h.mlUnique
      mbUnique := h.mbUnique
      slUnique := h.slUnique
      sbToSl := ?_ }
  · intro p hp
    exact (h.bindingsWf p hp).mono hΓΔ
  · intro π_l ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisj, hrel⟩ := h.mlToMb hread
    exact ⟨π_b, α_b₀, α_b, τ_p, v_cur,
      hborrow, hdisj, hrel.mono hΓΔ⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisj, hrel⟩ := h.mbToMl hread
    exact ⟨π_l, α_l₀, α_l, τ_f, τs,
      hloan, hdisj, hrel.mono hΓΔ⟩
  · intro π_b ℓ P α₀ τ₀ α τ hread
    obtain ⟨π_l, π', β, v_l, v', hloan,
      hle, hpe, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, π', β, v_l, v', hloan,
      hΓΔ.lftLe hle, hpe.mono hΓΔ, hsub.mono hΓΔ⟩

theorem Env.SimInvariant.toReorgInvariant
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant Γ [] Ω)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    (hall : BC.AllEndable Γ Alpha Ω.toBC)
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω'_r) :
    Env.ReorgInvariant Γ Alpha Ω'_r Ω := by
  have hwf : Env.WellFormedAndLive Γ Ω := by
    simpa [Env.consAnonList] using hinv.1.1
  exact ⟨hwf.lftWf, hgroup,
    Env.SimInvariant.allEndable_of_toBC hall,
    hwf.allLive,
    ⟨Ω.toBC, rfl, hend⟩,
    Env.WellFormed.mono (BC.Ctx.Le.killSet_self Γ Alpha)
      hwf.toWellFormed,
    Env.AnonDroppable.mono
      (BC.Ctx.Le.killSet_self Γ Alpha) hinv.1.2,
    by simpa [Env.consAnonList] using hinv.2⟩

end BorrowCheck.LLBCA

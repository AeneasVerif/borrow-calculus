module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Values
public import BorrowCheck.LLBCA.Proofs.Subtyping
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeWeak
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Value.WeakWellFormed.subtype {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ)
    (h : Subtype D Δ Γ Α Λ v v') : v'.WeakWellFormed D Δ :=
  (h.weak_compat hD hw).1

theorem EnvSubtypeAux.lookup {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Λ : Finset LoanId} {es es' : List EnvElem} {i : Nat} {v' : Value}
    (h : EnvSubtypeAux D Δ Γ Λ es es') (hl : (Env.mk es').lookup i = some v') :
    ∃ v Λ', (Env.mk es).lookup i = some v ∧ Λ ⊆ Λ' ∧ Subtype D Δ Γ ∅ Λ' v v' := by
  induction es generalizing Λ es' i with
  | nil =>
      cases es' with
      | nil => simp [Env.lookup, Env.bindings] at hl
      | cons e es' =>
          cases e with
          | binding b v => cases h
          | frame => cases h
  | cons e es ih =>
      cases es' with
      | nil =>
          cases e with
          | binding b v => cases h
          | frame => cases h
      | cons e' es' =>
          cases e with
          | frame =>
              cases e' with
              | binding b v => cases h
              | frame =>
                  simpa [Env.lookup, Env.bindings] using ih h hl
          | binding b v =>
              cases e' with
              | frame => cases h
              | binding b' w =>
                  obtain ⟨rfl, hv, ht⟩ := h
                  cases i with
                  | zero =>
                      simp [Env.lookup, Env.bindings] at hl
                      subst v'
                      exact ⟨v, Λ, rfl, Finset.Subset.refl _, hv⟩
                  | succ i =>
                      have hl' : (Env.mk es').lookup i = some v' := by
                        simpa [Env.lookup, Env.bindings] using hl
                      obtain ⟨u, Λ', hu, hΛ, hsub⟩ := ih ht hl'
                      exact ⟨u, Λ', by simpa [Env.lookup, Env.bindings] using hu,
                        Finset.Subset.trans Finset.subset_union_left hΛ, hsub⟩

theorem EnvSubtype.lookup {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {v' : Value}
    (h : EnvSubtype D Δ Γ Ω Ω') (hl : Ω'.lookup i = some v') :
    ∃ v Λ, Ω.lookup i = some v ∧ Ω.loanSet ⊆ Λ ∧
      Subtype D Δ (Γ.extend Ω.hidden []) ∅ Λ v v' :=
  EnvSubtypeAux.lookup h hl

theorem EnvSubtype.weak_bindings {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hD : D.WellFormed)
    (h : EnvSubtype D Δ Γ Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ) :
    ∀ p ∈ Ω'.bindings, p.2.WeakWellFormed D Δ := by
  intro p hp
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hp
  have hl : Ω'.lookup i = some p.2 := by
    simp only [Env.lookup, List.getElem?_eq_getElem hi, he, Option.map_some]
  obtain ⟨v, Λ, hs, hΛ, hsub⟩ := h.lookup hl
  obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hs
  exact (hw (b, v) hb).subtype hD hsub

theorem EnvSubtype.closedCycles {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') (hc : Ω.ClosedCycles) :
    Ω'.ClosedCycles := by
  apply Env.ClosedCycles.of_roots
  intro i v' hl
  obtain ⟨v, Λ, hv, hΛ, hsub⟩ := h.lookup hl
  exact hsub.closedCycles (hc.root hv)

end BorrowCheck.LLBCA

end

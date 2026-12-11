module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PmbAnchorsHiddenEnlarge
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd

/-!
# `Env.PmbAnchorsHidden` at Reorg-Fold

Proof-only. Moved from `Reorg/PmbAnchorsHiddenSteps.lean` (names unchanged), below `Reorg/Fold.lean` in
the import DAG so that the producer `fold_hide_sim` can use them (`reports/bc3-w2-ki-reorg.md`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- The value-level form of the value at a path of `Ω`. -/
theorem Env.PmbAnchorsHidden.envRead {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (h : Env.PmbAnchorsHidden Γ Ω) (hr : EnvRead Ω π v) :
    Value.PmbAnchorsHidden (Env.hctx Γ Ω) v := by
  cases hr with
  | base hl hr₀ =>
      obtain ⟨b₀, hm⟩ := Env.mem_bindings_of_lookup hl
      exact (Env.pmbAnchorsHidden_iff.mp h b₀ _ hm).read hr₀


/-- Two ADT values with the same fields have the same pinned mutable borrows. -/
theorem Value.PmbAnchorsHidden.adt_fields {K : BC.LftCtx} {T T' : String} {n n' : Nat}
    {cons cons' : Bool} {αs αs' : Option AdtHeader} {τs τs' : List BC.Ty} {υs : List Value}
    {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool}
    (h : Value.PmbAnchorsHidden K (.adt T n cons αs τs υs ηs ζ φ)) :
    Value.PmbAnchorsHidden K (.adt T' n' cons' αs' τs' υs ηs' ζ' φ') := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hread hα
  cases Q with
  | nil => cases Read.det hread (Read.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hread
      have he : (Value.adt T n cons αs τs υs ηs ζ φ).childAt e =
          (Value.adt T' n' cons' αs' τs' υs ηs' ζ' φ').childAt e := by
        cases e with
        | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl
      exact h (e :: Q) ℓ α₀ β τ_p_0 τ_p τ_c u (Read.cons_iff.mpr ⟨c, he.trans hc, hrc⟩) hα

/-- A no-borrow-loan path goes from a node to its child. -/
theorem Value.NoBorrowLoanPath.child {w c : Value} {e : PathElem} {P : PathElems}
    (h : w.NoBorrowLoanPath (e :: P)) (hc : w.childAt e = some c) : c.NoBorrowLoanPath P := by
  unfold Value.NoBorrowLoanPath at h
  split at h
  next => simp_all
  next v Pi => simp_all [Value.childAt]
  next vs i Pi =>
      obtain ⟨v, hv, hP⟩ := h
      simp only [Value.childAt] at hc
      simp_all
  next vs i Pi =>
      obtain ⟨v, hv, hP⟩ := h
      simp only [Value.childAt] at hc
      simp_all
  next => exact h.elim

/-- **A no-borrow-loan path crosses no pinned mutable borrow.** -/
theorem Value.NoBorrowLoanPath.not_pinned_above : ∀ {w : Value} {R S : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {u : Value},
    w.NoBorrowLoanPath (R ++ .deref :: S) → ¬ Read w R (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)
  | w, [], S, ℓ, α₀, β, τ_p_0, τ_p, τ_c, u, h, hr => by
      obtain rfl := Read.det hr (Read.base rfl rfl)
      simp [Value.NoBorrowLoanPath] at h
  | w, e :: R, S, ℓ, α₀, β, τ_p_0, τ_p, τ_c, u, h, hr => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact Value.NoBorrowLoanPath.not_pinned_above (Value.NoBorrowLoanPath.child h hc) hrc

open Classical in
/-- **Reorg-Fold keeps `Env.PmbAnchorsHidden`**: the fold has no anchor and the fields of the
    folded value, and its hidden lifetimes `γ⃗` are taken from the live ones. -/
theorem Env.PmbAnchorsHidden.fold {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {v v' : Value} {γs : List Lifetime} (h : Env.PmbAnchorsHidden Γ Ω) (hr : EnvRead Ω π v)
    (hf : FoldValue D Δ Γ none γs v v') (hγ : γs.toFinset ⊆ Γ.live) (hw : EnvWrite Ω π v' Ω') :
    Env.PmbAnchorsHidden (Γ.kill γs.toFinset) Ω' := by
  have hv := h.envRead hr
  cases hf with
  | @value T T_d n₀ αs' τs τs' τf υs φ hv₀ hv₁ =>
      subst hv₀ hv₁
      have hp := hw.hidden_perm hr
      simp only [Value.hidden] at hp
      have hp' : Ω'.hidden.Perm (Ω.hidden ++ γs) := by
        have h' : (Ω'.hidden ++ Values.hidden υs).Perm ((Ω.hidden ++ γs) ++ Values.hidden υs) := by
          simpa only [List.nil_append, List.append_assoc] using hp
        exact (List.perm_append_right_iff _).mp h'
      refine h.envWrite hw hr ?_ hv.adt_fields (fun _ => by simp only [Value.AnchorsDead]; exact id)
      intro x hx
      rw [Env.hctx_live] at hx ⊢
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp hx).1
      · rcases List.mem_append.mp (hp'.mem_iff.mp (List.mem_toFinset.mp hx)) with hx | hx
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
        · exact Finset.mem_union_left _ (hγ (List.mem_toFinset.mpr hx))

/-- **Reorg-AddIfThenElse keeps `Env.PmbAnchorsHidden`**: the conditional wraps the value it
    overwrites. -/
theorem Env.PmbAnchorsHidden.addIfThenElse {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {v : Value}
    {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty} (h : Env.PmbAnchorsHidden Γ Ω)
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.ifThenElse s b v τ_i_0 τ) Ω') :
    Env.PmbAnchorsHidden Γ Ω' := by
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω := hw.hctx_eq hr (by simp [Value.folds])
  have hv := h.envRead hr
  refine h.envWrite hw hr (by rw [hW]) ?_ (fun _ => by simp only [Value.AnchorsDead]; exact id)
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c u hread hα
  obtain ⟨Q, rfl, hi⟩ := hread.ifThenElse_payload (by intro he; cases he)
  exact hv Q ℓ α₀ β τ_p_0 τ_p τ_c u hi hα

end BorrowCheck.LLBCA

end

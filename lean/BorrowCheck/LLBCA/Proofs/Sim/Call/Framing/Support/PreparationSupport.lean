module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A proof-only certificate retained by actual initial/snapshot constructions.
It does not assert these properties of arbitrary preparation or refinement. -/
structure PreparationSupport (Ω Ω' : Env) : Prop where
  payloads : ∀ Γ₀,
    (∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) →
    ∀ b ∈ Ω'.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀
  lifetimes : List.Forall₂ (fun p q : Binder × Value =>
    ∀ Ξ, p.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
      q.2.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ) Ω.bindings Ω'.bindings

theorem PreparationSupport.refl (Ω : Env) : PreparationSupport Ω Ω :=
  ⟨fun _ h => h, List.forall₂_same.mpr (fun _ _ _ h => h)⟩

theorem PreparationSupport.trans {Ω Ω₁ Ω₂ : Env}
    (h : PreparationSupport Ω Ω₁) (h' : PreparationSupport Ω₁ Ω₂) :
    PreparationSupport Ω Ω₂ := by
  refine ⟨fun Γ₀ hv => h'.payloads Γ₀ (h.payloads Γ₀ hv), ?_⟩
  have hl := h.lifetimes
  have hr := h'.lifetimes
  generalize Ω.bindings = xs at hl ⊢
  generalize Ω₁.bindings = ys at hl hr
  generalize Ω₂.bindings = zs at hr ⊢
  induction hl generalizing zs with
  | nil =>
      cases hr with
      | nil => exact .nil
  | cons hxy htail ih =>
      cases hr with
      | cons hyz htail' =>
          exact .cons (fun Ξ hv => hyz Ξ (hxy Ξ hv)) (ih _ htail')

theorem PreparationSupport.caller_frozen {Ω Ω' : Env}
    (h : PreparationSupport Ω Ω') (hf : Ω.frames = Ω'.frames)
    {Γ₀ : BC.LftCtx} (hv : Env.OuterFramesFrozen Γ₀ Ω.outFrames) :
    Env.OuterFramesFrozen Γ₀ Ω'.outFrames :=
  binding_validity_caller_frozen hf h.lifetimes hv

theorem PreparationSupport.update {Ω : Env} {i : Nat} {v w : Value}
    (hl : Ω.lookup i = some v)
    (hlive : ∀ Ξ, v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ →
      w.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Ξ)
    (hvar : ∀ Γ₀, (∀ {Q name c}, Read v Q (.var name c) → c.Frozen Γ₀) →
      ∀ {Q name c}, Read w Q (.var name c) → c.Frozen Γ₀) :
    PreparationSupport Ω (Ω.update i w) := by
  constructor
  · intro Γ₀ hvars p hp Q name c hr
    rcases Env.mem_bindings_update Ω i w p hp with hp | ⟨he, old, hm, hlook⟩
    · exact hvars p hp hr
    · have heq := Option.some.inj (hlook.symm.trans hl)
      subst old
      rw [he] at hr
      exact hvar Γ₀ (hvars (p.1, v) hm) hr
  · obtain ⟨⟨b, old⟩, hg, he⟩ := Option.map_eq_some_iff.mp hl
    change old = v at he
    subst old
    rw [Env.bindings_update _ _ _ hg]
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp, ?_⟩
    intro j hj hj' Ξ hv
    simp only [List.get_eq_getElem] at hv ⊢
    by_cases he : j = i
    · subst j
      simp only [List.getElem_set_self]
      rw [(List.getElem?_eq_some_iff.mp hg).2] at hv
      exact hlive Ξ hv
    · simpa [List.getElem_set, Ne.symm he] using hv

end BorrowCheck.LLBCA.Call

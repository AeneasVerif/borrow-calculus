module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A proof-only certificate retained by actual initial/snapshot constructions.
It does not assert these properties of arbitrary preparation or refinement. -/
structure PreparationSupport (Ω Ω' : Env) : Prop where
  payloads : ∀ Γ₀,
    (∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.FrozenValue Γ₀) →
    ∀ b ∈ Ω'.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.FrozenValue Γ₀
  inits : List.Forall₂ (fun p q : Binder × Value => InitsTransport p.2 q.2)
    Ω.bindings Ω'.bindings

theorem PreparationSupport.refl (Ω : Env) : PreparationSupport Ω Ω :=
  ⟨fun _ h => h, List.forall₂_same.mpr (fun p _ => InitsTransport.refl p.2)⟩

theorem PreparationSupport.trans {Ω Ω₁ Ω₂ : Env}
    (h : PreparationSupport Ω Ω₁) (h' : PreparationSupport Ω₁ Ω₂) :
    PreparationSupport Ω Ω₂ := by
  refine ⟨fun Γ₀ hv => h'.payloads Γ₀ (h.payloads Γ₀ hv), ?_⟩
  have hl := h.inits
  have hr := h'.inits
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
          exact .cons (hxy.trans hyz) (ih _ htail')

theorem PreparationSupport.update {Ω : Env} {i : Nat} {v w : Value}
    (hl : Ω.lookup i = some v)
    (hinits : InitsTransport v w)
    (hvar : ∀ Γ₀, (∀ {Q name c}, Read v Q (.var name c) → c.FrozenValue Γ₀) →
      ∀ {Q name c}, Read w Q (.var name c) → c.FrozenValue Γ₀) :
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
    intro j hj hj'
    simp only [List.get_eq_getElem]
    by_cases he : j = i
    · subst j
      simp only [List.getElem_set_self]
      rw [(List.getElem?_eq_some_iff.mp hg).2]
      exact hinits
    · simp only [List.getElem_set_ne (Ne.symm he)]
      exact InitsTransport.refl _

end BorrowCheck.LLBCA.Call

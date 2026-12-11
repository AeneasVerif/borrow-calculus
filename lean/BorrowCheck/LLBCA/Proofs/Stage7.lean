module

public import BorrowCheck.LLBCA.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Anchors

/-!
# Stage-7 conjuncts on their real bodies

Proof-only. Lemmas on `Env.AnchorsAcyclic` (L10) and `Env.HiddenPinned2` (L7.2), stated on the
real bodies. The invariant fields hold the aliases `Env.AnchorsAcyclicW` and
`Env.HiddenPinned2W`, which are reducible to the real bodies; producers go through `….ofReal`,
consumers through `….real`, both the identity.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `anchors_acyclic` only reads the anchor pairs: it survives a step whose anchor pairs are among
    the source's. -/
theorem Env.AnchorsAcyclic.of_subset {Ω Ω' : Env} (h : Env.AnchorsAcyclic Ω)
    (hsub : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) : Env.AnchorsAcyclic Ω' := by
  intro ζ hc
  have key : ∀ {a b}, Relation.TransGen (fun a b => (a, b) ∈ Ω'.anchors) a b →
      Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) a b := by
    intro a b hab
    induction hab with
    | single h₁ => exact .single (hsub _ h₁)
    | tail _ h₁ ih => exact ih.tail (hsub _ h₁)
  exact h ζ (key hc)

/-- `anchors_acyclic` survives a step with the same anchor pairs. -/
theorem Env.AnchorsAcyclic.of_anchors_eq {Ω Ω' : Env} (h : Env.AnchorsAcyclic Ω)
    (heq : Ω'.anchors = Ω.anchors) : Env.AnchorsAcyclic Ω' :=
  h.of_subset fun _ hp => heq ▸ hp

/-- Alias form of `Env.AnchorsAcyclic.of_subset`. -/
theorem Env.AnchorsAcyclicW.of_subset {Ω Ω' : Env} (h : Env.AnchorsAcyclicW Ω)
    (hsub : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) : Env.AnchorsAcyclicW Ω' :=
  Env.AnchorsAcyclicW.ofReal (h.real.of_subset hsub)

/-- Alias form of `Env.AnchorsAcyclic.of_anchors_eq`. -/
theorem Env.AnchorsAcyclicW.of_anchors_eq {Ω Ω' : Env} (h : Env.AnchorsAcyclicW Ω)
    (heq : Ω'.anchors = Ω.anchors) : Env.AnchorsAcyclicW Ω' :=
  Env.AnchorsAcyclicW.ofReal (h.real.of_anchors_eq heq)

/-- `anchors_acyclic` only reads the folds: it survives a step whose folds are among the
    source's. -/
theorem Env.AnchorsAcyclic.of_folds_subset {Ω Ω' : Env} (h : Env.AnchorsAcyclic Ω)
    (hsub : ∀ f ∈ Ω'.folds, f ∈ Ω.folds) : Env.AnchorsAcyclic Ω' :=
  h.of_subset fun p hp => by
    obtain ⟨f, hf, hpf⟩ := List.mem_flatMap.mp hp
    exact List.mem_flatMap.mpr ⟨f, hsub f hf, hpf⟩

/-- Alias form of `Env.AnchorsAcyclic.of_folds_subset`. -/
theorem Env.AnchorsAcyclicW.of_folds_subset {Ω Ω' : Env} (h : Env.AnchorsAcyclicW Ω)
    (hsub : ∀ f ∈ Ω'.folds, f ∈ Ω.folds) : Env.AnchorsAcyclicW Ω' :=
  Env.AnchorsAcyclicW.ofReal (h.real.of_folds_subset hsub)

end BorrowCheck.LLBCA

end

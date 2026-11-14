module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenExtMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCoverHctx
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RvalueBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RenameInv
public import BorrowCheck.BC.Proofs.HR.Open

/-!
# A chain lifetime revealed by Reorg-Unfold protects the chain's target

`reports/bc3-hcs-design-v17.md` R27.25 §1, row *Unfold* (`Env.prot_of_reveal_chain`).

Reorg-Unfold reveals the hidden lifetimes `η⃗` of a folded value under fresh live names `γ⃗`.
If a lifetime `η` of `η⃗` lies on the anchor chain of a hidden `α₀` that is not itself revealed
(`η ∈ chain_Ω(α₀)`, `α₀ ∈ hidden(Ω) ∖ η⃗`), then after the step `α₀` is reached from the live
`ρ(η) ∈ γ⃗` along the surviving anchor pairs, so `α₀ ∈ prot(Γ ∪ {γ⃗, ∅}, Ω')`. A borrow that was
exempt from `pinned_dead_forms` only because it lay inside the unfolded value (which hid a chain
lifetime of its `α₀`) therefore stays outside the conjunct through `α₀ ∉ hidden ∖ prot`.

The statement is over the premises of `DirectReorg.unfold` only (no invariant is assumed): the
folded value read by the place, the freshness premise (for `|γ⃗| = |η⃗|`), the renaming and the
write. Reorg-Unfold's dead-anchor premise is not needed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- An env write swaps the folds of the overwritten value for those of the written one. -/
theorem EnvWrite.folds_swap_revealChain {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) :
    (old.folds ++ Ω'.folds).Perm (new.folds ++ Ω.folds) := by
  cases hw with
  | base hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hrd =>
          rw [hl] at hl'
          cases hl'
          exact Env.folds_swap_perm hl hrd hwv

/-- A revealed lifetime is mapped to one of the fresh names. -/
theorem renameMap_mem_revealChain {a : Lifetime} :
    ∀ {ηs γs : List Lifetime}, ηs.length = γs.length → a ∈ ηs → renameMap ηs γs a ∈ γs
  | [], _, _, h => by simp at h
  | _ :: _, [], hlen, _ => by simp at hlen
  | η :: ηs, γ :: γs, hlen, h => by
      unfold renameMap
      simp only [List.zip_cons_cons, List.lookup_cons]
      by_cases he : a = η
      · subst he
        simp
      · have hne : (a == η) = false := by simpa using he
        simp only [hne]
        have ih := renameMap_mem_revealChain (ηs := ηs) (γs := γs) (by simpa using hlen)
          ((List.mem_cons.mp h).resolve_left he)
        unfold renameMap at ih
        exact List.mem_cons_of_mem _ ih

/-- The folds of the environment after Reorg-Unfold: every fold of `Ω` other than the unfolded
    one survives, renamed. -/
theorem unfold_folds_mem_revealChain {Ω Ω' : Env} {π : Path} {T : String}
    {αs : List (Option Lifetime)} {θ₀ : BC.Value} {τs : List BC.Value} {υs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {ρ : Lifetime → Lifetime}
    (hr : EnvRead Ω π (.adt T 0 false (some (αs, θ₀)) τs υs ηs ζ φ))
    (hw : EnvWrite (Ω.rename ρ) π
      (.adt T 0 true none τs (υs.map (Value.rename ρ)) [] none false) Ω')
    {f : List Lifetime × Option Lifetime} (hf : f ∈ Ω.folds) (hne : f ≠ (ηs, ζ)) :
    foldMap ρ f ∈ Ω'.folds := by
  have hp := hw.folds_swap_revealChain (hr.rename ρ)
  rw [Value.folds_rename, Env.folds_rename] at hp
  simp only [Value.folds, List.map_cons, Values.folds_rename] at hp
  have htop : (ηs, ζ) ∈ Ω.folds := by
    cases hr with
    | base hl hrd =>
        obtain ⟨⟨b, root⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
        exact Env.mem_folds_of_mem_bindings (List.mem_of_getElem? hget)
          (Read.folds_subset hrd _ (by simp [Value.folds]))
  have hΩ := ((List.perm_cons_erase htop).map (foldMap ρ))
  have hfE : foldMap ρ f ∈ (Ω.folds.erase (ηs, ζ)).map (foldMap ρ) :=
    List.mem_map_of_mem ((List.mem_erase_of_ne hne).mpr hf)
  have h1 := hp.count_eq (foldMap ρ f)
  have h2 := hΩ.count_eq (foldMap ρ f)
  have h3 := List.count_pos_iff.mpr hfE
  simp only [List.map_cons, List.count_cons, List.count_append] at h1 h2
  exact List.count_pos_iff.mp (by omega)

/-- After Reorg-Unfold, an anchor pair of `Ω` whose target is not revealed survives, renamed. -/
theorem unfold_anchors_mem_revealChain {Ω Ω' : Env} {π : Path} {T : String}
    {αs : List (Option Lifetime)} {θ₀ : BC.Value} {τs : List BC.Value} {υs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {ρ : Lifetime → Lifetime}
    (hr : EnvRead Ω π (.adt T 0 false (some (αs, θ₀)) τs υs ηs ζ φ))
    (hw : EnvWrite (Ω.rename ρ) π
      (.adt T 0 true none τs (υs.map (Value.rename ρ)) [] none false) Ω')
    {a b : Lifetime} (hab : (a, b) ∈ Ω.anchors) (hb : b ∉ ηs) :
    (ρ a, ρ b) ∈ Ω'.anchors := by
  obtain ⟨f, hf, hfa⟩ := List.mem_flatMap.mp hab
  obtain ⟨ηs_f, ζ_f⟩ := f
  cases ζ_f with
  | none => simp [foldAnchors] at hfa
  | some z =>
      simp only [foldAnchors, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_map, Prod.mk.injEq] at hfa
      obtain ⟨y, hy, hza, hyb⟩ := hfa
      subst hza hyb
      have hne : (ηs_f, some z) ≠ (ηs, ζ) := fun he => hb (by
        rw [Prod.mk.injEq] at he
        rw [← he.1]
        exact hy)
      have hm := unfold_folds_mem_revealChain hr hw hf hne
      refine List.mem_flatMap.mpr ⟨_, hm, ?_⟩
      simp only [foldMap, Option.map_some, foldAnchors, Option.toList_some, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      exact List.mem_map_of_mem (f := fun η => (ρ z, η)) (List.mem_map_of_mem hy)

/-- After Reorg-Unfold, a hidden lifetime of `Ω` that is not revealed stays hidden, renamed. -/
theorem unfold_hidden_mem_revealChain {Ω Ω' : Env} {π : Path} {T : String}
    {αs : List (Option Lifetime)} {θ₀ : BC.Value} {τs : List BC.Value} {υs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {ρ : Lifetime → Lifetime}
    (hr : EnvRead Ω π (.adt T 0 false (some (αs, θ₀)) τs υs ηs ζ φ))
    (hw : EnvWrite (Ω.rename ρ) π
      (.adt T 0 true none τs (υs.map (Value.rename ρ)) [] none false) Ω')
    {x : Lifetime} (hx : x ∈ Ω.hidden) (hxη : x ∉ ηs) : ρ x ∈ Ω'.hidden := by
  rw [Env.hidden_eq_folds] at hx ⊢
  obtain ⟨f, hf, hxf⟩ := List.mem_flatMap.mp hx
  have hne : f ≠ (ηs, ζ) := by
    rintro rfl
    exact hxη hxf
  exact List.mem_flatMap.mpr
    ⟨_, unfold_folds_mem_revealChain hr hw hf hne, List.mem_map_of_mem hxf⟩

open Classical in
/-- **`Env.prot_of_reveal_chain`** (R27.25 §1, row *Unfold*). Reorg-Unfold reveals the hidden
    lifetimes `η⃗` of the folded value at `π` under the fresh names `γ⃗`. If some `η ∈ η⃗` lies on
    the anchor chain of a hidden lifetime `α₀` that is not revealed, then `α₀` is protected after
    the step: it is reached from the live `ρ(η)` along the surviving anchor pairs.

    The hypotheses are the premises of `DirectReorg.unfold` used by the argument (the place's
    read, `fresh` for `|γ⃗| = |η⃗|`, the renaming and the write), plus `α₀ ∈ hidden(Ω)`,
    `α₀ ∉ η⃗` and `η ∈ η⃗ ∩ chain_Ω(α₀)`. -/
theorem Env.prot_of_reveal_chain {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {π : Path}
    {T : String} {αs : List (Option Lifetime)} {θ₀ : BC.Value} {τs : List BC.Value}
    {υs : List Value} {ηs γs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {ρ : Lifetime → Lifetime}
    (hplace : Place Γ Ω p .mut (.adt T 0 false (some (αs, θ₀)) τs υs ηs ζ φ) π)
    (hfresh : BC.Fresh ηs.length γs (Γ.lifetimes ∪ (Ω.lifetimesNl \ ηs.toFinset)))
    (hρ : ρ = renameMap ηs γs)
    (hw : EnvWrite (Ω.rename ρ) π
      (.adt T 0 true none τs (υs.map (Value.rename ρ)) [] none false) Ω')
    {α₀ : Lifetime} (hα₀ : α₀ ∈ Ω.hidden) (hα₀η : α₀ ∉ ηs)
    (hchain : ∃ η ∈ ηs, η ∈ Env.chain Ω α₀) :
    α₀ ∈ Env.prot (Γ.extend γs []) Ω' := by
  have hr := hplace.read_at_output
  have hlen : ηs.length = γs.length := hfresh.1.symm
  have hfix : ∀ x, x ∉ ηs → ρ x = x := fun x hx => hρ ▸ renameMap_of_not_mem hx
  -- the step from a revealed anchor `c` to an unrevealed hidden target `b`
  have hstep : ∀ c b, (c, b) ∈ Ω.anchors → c ∈ ηs → b ∉ ηs → b ∈ Ω.hidden →
      Env.Reaches Ω' (· ∈ (Γ.extend γs []).live) b := by
    intro c b hcb hc hb hbh
    refine ⟨ρ c, (BC.LftCtx.extend_nil_live Γ γs _).mpr (.inr (hρ ▸ renameMap_mem_revealChain hlen hc)),
      .single ⟨?_, ?_⟩⟩
    · have h := unfold_anchors_mem_revealChain hr hw hcb hb
      rwa [hfix b hb] at h
    · have h := unfold_hidden_mem_revealChain hr hw hbh hb
      rwa [hfix b hb] at h
  have key : ∀ a b, Relation.TransGen (Env.ChainStep Ω) a b → a ∈ ηs → b ∉ ηs →
      b ∈ Ω.hidden → Env.Reaches Ω' (· ∈ (Γ.extend γs []).live) b := by
    intro a b hab
    induction hab with
    | single h =>
        intro ha hb hbh
        exact hstep _ _ h.1 ha hb hbh
    | @tail c b _ hcb ih =>
        intro ha hb hbh
        by_cases hc : c ∈ ηs
        · exact hstep _ _ hcb.1 hc hb hbh
        · obtain ⟨z, hz, hzc⟩ := ih ha hc hcb.2
          refine ⟨z, hz, .tail hzc ⟨?_, ?_⟩⟩
          · have h := unfold_anchors_mem_revealChain hr hw hcb.1 hb
            rwa [hfix c hc, hfix b hb] at h
          · have h := unfold_hidden_mem_revealChain hr hw hbh hb
            rwa [hfix b hb] at h
  obtain ⟨η, hη, hηc⟩ := hchain
  have hT := (Finset.mem_filter.mp hηc).2
  have hreach := key η α₀ hT hη hα₀η hα₀
  have hα₀' : α₀ ∈ Ω'.hidden := by
    have h := unfold_hidden_mem_revealChain hr hw hα₀ hα₀η
    rwa [hfix α₀ hα₀η] at h
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hα₀', hreach⟩

end BorrowCheck.LLBCA

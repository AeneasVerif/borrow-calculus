module

public import BorrowCheck.LLBCA.Proofs.FrzMono
public import BorrowCheck.LLBCA.Proofs.ProtWP2

/-!
# Persistence of `reach_Ω(Z)` for `Z ⊆ Γ.frozen`, and `frz`

Proof-only (`reports/bc3-hcs-design-v17.md` R27.9 §4, "`reach(Z)`-persistence for `Z ⊆ frozen`";
`reports/bc3-refute-r272.md` F5; `reports/bc3-inv-g19.md`).

* `Env.reach_subset_frz`, `Env.reach_subset_prot`: for `Z ⊆ Γ.frozen`, `reach_Ω(Z)` is part of
  `frz(Γ, Ω)` and of `prot(Γ, Ω)` (the instance `Z = Γ.frozen` is `Env.frz_subset_prot`).
* `Env.reach_persist`: `reach_Ω(Z)` persists along any change of the environment keeping the anchor
  pairs whose shorter end is in `Z` or reached from `Z`; `Env.frz_persist` is the instance
  `Z = Γ.frozen` (the frozen lifetimes only grow).
* `Env.not_mem_reach_of_dead_fold` (**Unfold never renames a name of `frz`**, F5): the hidden list
  of a fold with a dead anchor contains no lifetime reached from a live (in particular a frozen)
  lifetime, because the hidden lists have no duplicate (`hidden_wf`), so the only anchor pairs into
  them are the fold's own, whose anchor is dead.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- For `Z ⊆ Γ.frozen`, `reach_Ω(Z) ⊆ frz(Γ, Ω)`. -/
theorem Env.reach_subset_frz {Γ : BC.LftCtx} {Ω : Env} {Z : Finset Lifetime}
    (hZ : Z ⊆ Γ.frozen) : Ω.reach Z ⊆ Env.frz Γ Ω :=
  Env.reach_mono hZ

/-- For `Z ⊆ Γ.frozen`, `reach_Ω(Z) ⊆ prot(Γ, Ω)` (generalizes `Env.frz_subset_prot`). -/
theorem Env.reach_subset_prot {Γ : BC.LftCtx} {Ω : Env} {Z : Finset Lifetime}
    (hZ : Z ⊆ Γ.frozen) : Ω.reach Z ⊆ Env.prot Γ Ω :=
  Env.reach_mono (hZ.trans Γ.frozenLive)

/-- **Persistence of `reach_Ω(Z)`**: along a change of the environment keeping every anchor pair
    whose shorter end is in `Z` or reached from `Z`, and a growth of `Z`. -/
theorem Env.reach_persist {Ω Ω' : Env} {Z Z' : Finset Lifetime} (hZ : Z ⊆ Z')
    (ha : ∀ a b, (a, b) ∈ Ω.anchors → (a ∈ Z ∨ a ∈ Ω.reach Z) → (a, b) ∈ Ω'.anchors) :
    Ω.reach Z ⊆ Ω'.reach Z' := by
  intro η hη
  obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hη
  have key : ∀ b, Relation.TransGen (Env.AnchorStep Ω) ζ b →
      Relation.TransGen (Env.AnchorStep Ω') ζ b := by
    intro b h
    induction h with
    | single hs =>
        exact .single (Env.anchorStep_iff.mpr (ha _ _ hs.1 (.inl hζ)))
    | @tail c d hcd hs ih =>
        exact .tail ih (Env.anchorStep_iff.mpr (ha _ _ hs.1 (.inr (Env.mem_reach.mpr ⟨ζ, hζ, hcd⟩))))
  exact Env.mem_reach.mpr ⟨ζ, hZ hζ, key η hr⟩

/-- **Persistence of `frz`** (`Env.reach_persist` at `Z = Γ.frozen`): the frozen lifetimes only
    grow, and the anchor pairs out of a frozen or `frz` lifetime are kept. -/
theorem Env.frz_persist {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} (hfr : Γ.frozen ⊆ Γ'.frozen)
    (ha : ∀ a b, (a, b) ∈ Ω.anchors → (a ∈ Γ.frozen ∨ a ∈ Env.frz Γ Ω) → (a, b) ∈ Ω'.anchors) :
    Env.frz Γ Ω ⊆ Env.frz Γ' Ω' :=
  Env.reach_persist hfr ha

/-- The shorter end of an anchor pair into a hidden list is the anchor of that list's fold: the
    hidden lists have no duplicate. -/
theorem Env.anchor_source_eq_of_fold {Ω : Env} (hnd : Ω.hidden.Nodup)
    {γs : List Lifetime} {ζ : Option Lifetime} (hf : (γs, ζ) ∈ Ω.folds) {γ z : Lifetime}
    (hγ : γ ∈ γs) (hz : (z, γ) ∈ Ω.anchors) : ζ = some z := by
  obtain ⟨ηs, hf', hη⟩ := Env.mem_anchors.mp hz
  rw [Env.hidden_eq_folds, List.nodup_flatMap] at hnd
  by_cases hne : (ηs, some z) = (γs, ζ)
  · simp only [Prod.mk.injEq] at hne
    exact hne.2.symm
  · have : Std.Symm (Function.onFun List.Disjoint fun f : List Lifetime × Option Lifetime => f.1) :=
      ⟨fun _ _ h => List.disjoint_comm.mp h⟩
    exact absurd hγ (List.disjoint_left.mp (hnd.2.forall hf' hf hne) hη)

/-- **No lifetime hidden by a fold with a dead anchor is reached from a live lifetime**: the last
    anchor pair of the path is the fold's own (`Env.anchor_source_eq_of_fold`), and its shorter end
    is live or hidden, while the anchor is dead in `Γ^Ω`. -/
theorem Env.not_mem_reach_of_dead_fold {Γ : BC.LftCtx} {Ω : Env} (hnd : Ω.hidden.Nodup)
    {ηs : List Lifetime} {ζ : Option Lifetime} (hf : (ηs, ζ) ∈ Ω.folds)
    (hdead : BC.LftDead (Env.hctx Γ Ω) ζ) {Z : Finset Lifetime} (hZ : Z ⊆ Γ.live) {η : Lifetime}
    (hη : η ∈ ηs) : η ∉ Ω.reach Z := by
  intro hr
  obtain ⟨ζ₀, hζ₀, ht⟩ := Env.mem_reach.mp hr
  obtain ⟨a, ha, hs⟩ := Relation.TransGen.tail'_iff.mp ht
  have hlive : a ∈ (Env.hctx Γ Ω).live := by
    rw [Env.hctx_live]
    rcases Relation.ReflTransGen.cases_tail ha with rfl | ⟨c, -, hc⟩
    · exact Finset.mem_union_left _ (hZ hζ₀)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hc.2)
  have he := Env.anchor_source_eq_of_fold hnd hf hη hs.1
  subst he
  exact BC.LftDead.some_iff.mp hdead hlive

/-- **Unfold never renames a name of `frz`** (`reports/bc3-refute-r272.md` F5): the renamed
    names are the hidden list of the unfolded fold, whose anchor is dead. -/
theorem Env.not_mem_frz_of_dead_fold {Γ : BC.LftCtx} {Ω : Env} (hnd : Ω.hidden.Nodup)
    {ηs : List Lifetime} {ζ : Option Lifetime} (hf : (ηs, ζ) ∈ Ω.folds)
    (hdead : BC.LftDead (Env.hctx Γ Ω) ζ) {η : Lifetime} (hη : η ∈ ηs) : η ∉ Env.frz Γ Ω :=
  Env.not_mem_reach_of_dead_fold hnd hf hdead Γ.frozenLive hη

/-- The twin of `Env.not_mem_frz_of_dead_fold` on `prot`. -/
theorem Env.not_mem_prot_of_dead_fold {Γ : BC.LftCtx} {Ω : Env} (hnd : Ω.hidden.Nodup)
    {ηs : List Lifetime} {ζ : Option Lifetime} (hf : (ηs, ζ) ∈ Ω.folds)
    (hdead : BC.LftDead (Env.hctx Γ Ω) ζ) {η : Lifetime} (hη : η ∈ ηs) : η ∉ Env.prot Γ Ω :=
  Env.not_mem_reach_of_dead_fold hnd hf hdead subset_rfl hη

end BorrowCheck.LLBCA

end

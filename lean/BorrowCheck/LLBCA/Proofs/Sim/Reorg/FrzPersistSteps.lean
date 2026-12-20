module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReachPersistEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenSteps
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RvalueBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.EnlargeRead
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCoverHctx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RenameInv

/-!
# `frz` only grows along a reorganization step (up to the step's renaming)

Proof-only (`reports/bc3-refute-r272.md` F5, "`frz` only grows in a callee: TRUE up to injective
renaming"; "Unfold never renames a name in `frz`: TRUE"; `reports/bc3-hcs-design-v17.md` R27.9 §4).
In a callee the frozen lifetimes are those of the callee's context, which every reorganization step
keeps (`Call.DirectReorg.keepsFrozen`). `DirectReorg.frz_persist`: every step maps `frz(Γ, Ω)` into
`frz(Γ', Ω')` by a map fixing `Γ.frozen` — the identity, except for Reorg-SubstLifetimes and
Reorg-RenameHidden, which rename. Reorg-Unfold renames, but no name of `frz`
(`Env.not_mem_frz_of_dead_fold`), so its map is the identity.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A write keeping the anchor pairs of the overwritten value keeps the anchor pairs. -/
private theorem EnvWrite.anchors_keep {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hal : new.anchorList = old.anchorList) :
    ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors :=
  fun p hp => (hw.anchors_iff_of_anchorList hr hal p).mpr hp

/-- The rule premises of Reorg-Forget-MutableBorrow are a `ForgetSteps` sequence. -/
theorem ForgetSteps.of_rule {Δ : TyVarCtx} {Γ : BC.LftCtx} {β : Lifetime} {v₀ : Value} {n : Nat}
    {Pis : List PathElems} {γss : List (List Lifetime)} {vs us us' : List Value}
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenv : vs.length = n + 1)
    (hlenu : us.length = n) (hlenu' : us'.length = n) (h0 : vs[0] = v₀)
    (hsteps : ∀ k (hk : k < n),
      vs[k].NoBorrowLoanPath Pis[k] ∧
      Read vs[k] Pis[k] us[k] ∧
      FoldValue D Δ Γ (some β) γss[k] us[k] us'[k] ∧
      Write vs[k] Pis[k] us'[k] vs[k + 1])
    (hne : ∀ k (hk : k < n), γss[k] ≠ []) :
    ForgetSteps D Δ Γ β v₀ vs[n] n Pis γss vs us us' := by
  refine ⟨by omega, hlenγ, hlenv, hlenu, hlenu', ?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem (by omega), h0]
  · rw [List.getElem?_eq_getElem (by omega)]
  · intro k P γs v u u' v' hP hγ hv hu hu' hv'
    have hk : k < n := by
      have := (List.getElem?_eq_some_iff.mp hP).1
      omega
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp hP
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp hγ
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp hv
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp hu
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp hu'
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp hv'
    exact hsteps k hk
  · intro k γs hγ
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hγ
    exact hne k (by omega)

/-- **Reorg-Unfold keeps `reach_Ω(Z)` for `Z ⊆ Γ.frozen`, without renaming any of its names**: the
    renaming moves only the hidden list of the unfolded fold, none of which is reached from a live
    lifetime (`Env.not_mem_reach_of_dead_fold`) or frozen (`hidden_wf`), and the only anchor pairs
    the unfolding drops are the fold's own, whose anchor is dead. -/
theorem Env.reach_persist_unfold {Γ : BC.LftCtx} {Ω Ω' : Env} {Z : Finset Lifetime}
    (hZ : Z ⊆ Γ.frozen) {π : Path} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value}
    {ηs γs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} (hhw : Env.HiddenWf Γ Ω)
    (hr : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ))
    (hdead : BC.LftDead (Env.hctx Γ Ω) ζ)
    (hw : EnvWrite (Ω.rename (renameMap ηs γs)) π
      (.adt T n true none τs (υs.map (Value.rename (renameMap ηs γs))) [] none false) Ω') :
    Ω.reach Z ⊆ Ω'.reach Z := by
  set ρ := renameMap ηs γs with hρ
  have hnd : Ω.hidden.Nodup := hhw.1
  have hf : (ηs, ζ) ∈ Ω.folds := by
    cases hr with
    | base hl hread =>
        obtain ⟨b, hm⟩ := Env.mem_bindings_of_lookup hl
        exact Env.mem_folds_of_mem_bindings hm (hread.folds_subset _ (by simp [Value.folds]))
  have hηH : ∀ η ∈ ηs, η ∈ Ω.hidden := fun η hη => by
    rw [Env.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨_, hf, hη⟩
  have hfrH : ∀ a ∈ Γ.frozen, a ∉ ηs := fun a ha hη => by
    have : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hηH a hη),
        Finset.mem_union_right _ ha⟩
    rw [hhw.2.1] at this
    exact Finset.notMem_empty a this
  have hfix : ∀ a, (a ∈ Z ∨ a ∈ Ω.reach Z) → ρ a = a := fun a ha => by
    refine renameMap_of_not_mem ?_
    rcases ha with ha | ha
    · exact hfrH a (hZ ha)
    · exact fun hη => Env.not_mem_reach_of_dead_fold hnd hf hdead (hZ.trans Γ.frozenLive) hη ha
  have hrR := EnvRead.rename ρ hr
  simp only [Value.rename] at hrR
  have hp := hw.anchors_perm hrR
  simp only [Value.anchorList, Value.folds, List.flatMap_cons, foldAnchors, List.nil_append,
    Option.toList_none, List.flatMap_nil] at hp
  refine Env.reach_persist subset_rfl fun a b hab ha => ?_
  have hb : b ∈ Ω.reach Z := by
    have hs : Env.AnchorStep Ω a b := Env.anchorStep_iff.mpr hab
    rcases ha with ha | ha
    · exact Env.mem_reach.mpr ⟨a, ha, .single hs⟩
    · obtain ⟨z, hz, ht⟩ := Env.mem_reach.mp ha
      exact Env.mem_reach.mpr ⟨z, hz, .tail ht hs⟩
  have hR : (a, b) ∈ (Ω.rename ρ).anchors := by
    rw [(Env.hidden_anchors_rename ρ Ω).2]
    refine List.mem_map.mpr ⟨(a, b), hab, ?_⟩
    simp only [Prod.map, hfix a ha, hfix b (.inr hb)]
  have hnot : (a, b) ∉ (ζ.map ρ).toList.flatMap fun z => (ηs.map ρ).map fun η => (z, η) := by
    intro hm
    simp only [List.mem_flatMap, Option.mem_toList, Option.map_eq_some_iff,
      List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨-, ⟨z, rfl, rfl⟩, -, -, rfl, -⟩ := hm
    have hzl : z ∈ (Env.hctx Γ Ω).live := by
      rw [Env.hctx_live]
      have hρz : ρ z = z := by
        refine renameMap_of_not_mem fun hz => ?_
        exact BC.LftDead.some_iff.mp hdead
          (Finset.mem_union_right _ (List.mem_toFinset.mpr (hηH z hz)))
      rcases ha with ha | ha
      · exact Finset.mem_union_left _ (Γ.frozenLive (hZ (hρz ▸ ha)))
      · exact Finset.mem_union_right _ (Env.reach_subset_hidden Ω Z (hρz ▸ ha))
    exact BC.LftDead.some_iff.mp hdead hzl
  have hp' : (Ω'.anchors ++ (ζ.map ρ).toList.flatMap fun z => (ηs.map ρ).map fun η => (z, η)).Perm
      (Ω.rename ρ).anchors := by
    rw [← List.append_assoc] at hp
    exact (List.perm_append_right_iff _).mp hp
  rcases List.mem_append.mp (hp'.mem_iff.mpr hR) with hm | hm
  · exact hm
  · exact absurd hm hnot

/-- **Reorg-Unfold keeps `frz`** (`Env.reach_persist_unfold` at `Z = Γ.frozen`). -/
theorem Env.frz_persist_unfold {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value}
    {ηs γs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} (hhw : Env.HiddenWf Γ Ω)
    (hr : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ))
    (hdead : BC.LftDead (Env.hctx Γ Ω) ζ)
    (hw : EnvWrite (Ω.rename (renameMap ηs γs)) π
      (.adt T n true none τs (υs.map (Value.rename (renameMap ηs γs))) [] none false) Ω') :
    Env.frz Γ Ω ⊆ Env.frz (Γ.extend γs []) Ω' :=
  (Env.reach_persist_unfold subset_rfl hhw hr hdead hw).trans
    (Env.reach_mono fun a ha => (Call.KeepsFrozen.extend_nil Γ γs).1 a ha)

/-- Reorg-EnlargeCyclicSets keeps the anchor pairs: it rewrites stored sets only. -/
theorem EnlargeCyclicSets.anchors_keep {Γ : BC.LftCtx} {Ω Ω' : Env}
    (he : EnlargeCyclicSets Γ Ω Ω') : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors := by
  induction he with
  | refl => exact fun _ h => h
  | tail _ hstep ih =>
      intro p hp
      cases hstep with
      | mutable hrb hrl _ _ hw₁ hw₂ =>
          have h₁ := EnvWrite.anchors_keep hw₁ hrb (by simp [Value.anchorList, Value.folds]) p
            (ih p hp)
          exact EnvWrite.anchors_keep hw₂ (hw₁.enlargeMut_loan_read hrb hrl)
            (by simp [Value.anchorList, Value.folds]) p h₁
      | reserved hrl hrb _ _ hw₁ hw₂ =>
          have h₁ := EnvWrite.anchors_keep hw₁ hrl (by simp [Value.anchorList, Value.folds]) p
            (ih p hp)
          exact EnvWrite.anchors_keep hw₂ (hw₁.enlargeRes_borrow_read hrl hrb)
            (by simp [Value.anchorList, Value.folds]) p h₁

/-- **`reach_Ω(Z)`, `Z ⊆ Γ.frozen`, only grows along a reorganization step, up to the step's
    renaming** (`reports/bc3-refute-r272.md` F5): every step maps `reach_Ω(Z)` into `reach_Ω'(Z)` by
    a map fixing the frozen lifetimes — the renaming of Reorg-SubstLifetimes or Reorg-RenameHidden,
    and the identity otherwise. Fold, Forget-MutableBorrow and End kill no node of a chain from `Z`;
    the writes keep the anchor pairs; Reorg-Unfold renames no name reached from `Z`
    (`Env.reach_persist_unfold`). Only `hidden_wf` is needed (Reorg-Unfold). -/
theorem DirectReorg.reach_persist {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    {Z : Finset Lifetime} (hZ : Z ⊆ Γ.frozen) (hstep : DirectReorg D Δ Γ Ω Γ' Ω')
    (hhw : Env.HiddenWf Γ Ω) :
    ∃ σ : Lifetime → Lifetime, (∀ a ∈ Γ.frozen, σ a = a) ∧ (Ω.reach Z).image σ ⊆ Ω'.reach Z := by
  have hid : (∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) →
      ∃ σ : Lifetime → Lifetime, (∀ a ∈ Γ.frozen, σ a = a) ∧
        (Ω.reach Z).image σ ⊆ Ω'.reach Z := fun ha =>
    ⟨id, fun _ _ => rfl, by rw [Finset.image_id]; exact Env.reach_mono_of_anchors subset_rfl ha⟩
  cases hstep with
  | equiv _ _ hΩ =>
      subst hΩ
      exact hid fun _ h => h
  | freshLifetime _ _ hΩ =>
      subst hΩ
      exact hid fun _ h => h
  | addConstraint _ _ _ hΩ =>
      subst hΩ
      exact hid fun _ h => h
  | @collapseLifetimes σ α β hmap _ hnot hfixed hαH _ hΓ hΩ =>
      subst hΓ hΩ
      refine ⟨id, fun _ _ => rfl, ?_⟩
      rw [Finset.image_id]
      obtain ⟨-, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
      refine Env.reach_persist subset_rfl fun a b hab hsrc => ?_
      have hbH : b ∈ Ω.hidden := Env.mem_hidden_of_mem_anchors hab
      have hfa : σ a = a := by
        refine hfixed a fun he => ?_
        subst he
        rcases hsrc with h | h
        · exact hnot (hZ h)
        · exact hαH (List.mem_toFinset.mp (Env.reach_subset_hidden Ω Z h))
      have hfb : σ b = b := hfixed b fun he => hαH (he ▸ hbH)
      rw [ha]
      exact List.mem_map.mpr ⟨(a, b), hab, by simp only [Prod.map, hfa, hfb]⟩
  | @substLifetimes σ hinj hfixed hΓ hΩ =>
      subst hΓ hΩ
      obtain ⟨hh, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
      have himg : Z.image σ = Z :=
        (Finset.image_congr fun a ha => hfixed a (hZ ha)).trans Finset.image_id
      have := Env.reach_map_injective hinj hh ha Z
      rw [himg] at this
      exact ⟨σ, hfixed, this.symm.le⟩
  | subtype hΓ hs _ =>
      subst hΓ
      exact hid fun p hp => by rw [Call.EnvSubtype.anchors_eq hs]; exact hp
  | enlargeCyclicSets he hΓ =>
      subst hΓ
      exact hid he.anchors_keep
  | @endLifetimes Α _ hno _ hΓ hre _ _ hend =>
      subst hΓ
      have hfr : Γ.frozen ⊆ (Γ.kill Α).live := by
        rw [← hno.killSet_frozen]
        exact (Γ.kill Α).frozenLive
      exact ⟨id, fun _ _ => rfl, by
        rw [Finset.image_id]; exact Env.reach_persist_endLifetimes (hZ.trans hfr) hre hend⟩
  | freshSymbolic _ hp _ hw hΓ =>
      subst hΓ
      exact hid (EnvWrite.anchors_keep hw hp.read_at_output (by simp [Value.anchorList, Value.folds]))
  | addIfThenElseTrue _ hp' _ _ _ hw hΓ =>
      subst hΓ
      exact hid (EnvWrite.anchors_keep hw hp'.read_at_output (by simp [Value.anchorList, Value.folds]))
  | addIfThenElseFalse _ hp' _ _ _ hw hΓ =>
      subst hΓ
      exact hid (EnvWrite.anchors_keep hw hp'.read_at_output (by simp [Value.anchorList, Value.folds]))
  | fold hp hf _ _ _ _ hw _ hΩ hΓ =>
      subst hΩ hΓ
      cases hf with
      | value hv₀ hv₁ =>
          subst hv₀ hv₁
          exact hid (fun p hp' => EnvWrite.anchors_keep hw hp.read_at_output
            (by simp [Value.anchorList, Value.folds, foldAnchors]) p hp')
  | unfold hp hdead _ _ _ hρ _ hΓ hw hΩ =>
      subst hρ hΓ hΩ
      have hsub := Env.reach_persist_unfold hZ hhw hp.read_at_output hdead hw
      refine ⟨id, fun _ _ => rfl, ?_⟩
      rw [Finset.image_id]
      exact hsub
  | forgetMutBorrow hp hlenPi hlenγ _ hlenv hlenu hlenu' h0 hsteps hne _ _ _ _ _ _ hw _ hΩ hΓ =>
      subst hΩ hΓ
      have hs := ForgetSteps.of_rule hlenPi hlenγ hlenv hlenu hlenu' h0 hsteps hne
      refine hid (fun p hp' => hw.anchors_sub hp.read_at_output ?_ p hp')
      simp only [Value.anchorList, Value.folds]
      exact (List.sublist_append_left _ _).subperm.trans hs.hidden_anchors.2.symm.subperm
  | @renameHidden ρ hinj hfixΓ _ hΓ hΩ =>
      subst hΩ
      obtain ⟨hh, ha⟩ := Env.hidden_anchors_rename ρ Ω
      have hfix : ∀ a ∈ Γ.frozen, ρ a = a := fun a ha =>
        hfixΓ a (Finset.mem_union_right _ ha)
      have himg : Z.image ρ = Z :=
        (Finset.image_congr fun a ha => hfix a (hZ ha)).trans Finset.image_id
      have := Env.reach_map_injective hinj hh ha Z
      rw [himg] at this
      exact ⟨ρ, hfix, this.symm.le⟩
  | endDeadShrBorrow hr hw hΓ =>
      subst hΓ
      exact hid (EnvWrite.anchors_keep hw hr (by simp [Value.anchorList, Value.folds]))
  | pinDeadMutBorrow hr _ hw hΓ =>
      subst hΓ
      exact hid (EnvWrite.anchors_keep hw hr (by simp [Value.anchorList, Value.folds]))

/-- **`frz` only grows along a reorganization step, up to the step's renaming**
    (`DirectReorg.reach_persist` at `Z = Γ.frozen`, and the frozen lifetimes only grow,
    `Call.DirectReorg.keepsFrozen`). -/
theorem DirectReorg.frz_persist {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (hstep : DirectReorg D Δ Γ Ω Γ' Ω') (hhw : Env.HiddenWf Γ Ω) :
    ∃ σ : Lifetime → Lifetime, (∀ a ∈ Γ.frozen, σ a = a) ∧
      (Env.frz Γ Ω).image σ ⊆ Env.frz Γ' Ω' := by
  obtain ⟨σ, hσ, hsub⟩ := DirectReorg.reach_persist subset_rfl hstep hhw
  exact ⟨σ, hσ, hsub.trans (Env.reach_mono fun a ha => (Call.DirectReorg.keepsFrozen hstep).1 a ha)⟩

end BorrowCheck.LLBCA

end

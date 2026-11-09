module

public import BorrowCheck.LLBCA.Proofs.FrzMono
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenExtMaps

/-!
# Transport of `Env.prot` and `Env.chain` (L8 API, P2)

Permutation, inclusion and renaming transports of `Env.prot` and `Env.chain`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Real-body twins -/

/-- `prot` only reads the live lifetimes and the anchor pairs, up to permutation (the hidden
    end of an anchor pair is hidden, `Env.mem_hidden_of_mem_anchors`). -/
theorem Env.prot_congr_perm {Γ Γ' : LftCtx} {Ω Ω' : Env} (hl : Γ.live = Γ'.live)
    (ha : ∀ p, p ∈ Ω.anchors ↔ p ∈ Ω'.anchors) : Env.prot Γ Ω = Env.prot Γ' Ω' :=
  Finset.Subset.antisymm (Env.reach_mono_of_anchors hl.subset fun p h => (ha p).mp h)
    (Env.reach_mono_of_anchors hl.symm.subset fun p h => (ha p).mpr h)

/-- `chain` only reads the hidden lifetimes and the anchor pairs, up to permutation. -/
theorem Env.chain_congr_perm {Ω Ω' : Env} (hh : ∀ x, x ∈ Ω.hidden ↔ x ∈ Ω'.hidden)
    (ha : ∀ p, p ∈ Ω.anchors ↔ p ∈ Ω'.anchors) (α₀ : Lifetime) :
    Env.chain Ω α₀ = Env.chain Ω' α₀ := by
  have hs : Env.ChainStep Ω = Env.ChainStep Ω' := by
    funext a b
    exact propext (and_congr (ha (a, b)) (hh a))
  ext ζ
  rw [Env.mem_chain, Env.mem_chain, hs]

/-- `reach` only reads the sources that anchor something: a source of `Z` that anchors a pair is
    in `Z'`. -/
theorem Env.reach_subset_of_sources {Ω : Env} {Z Z' : Finset Lifetime}
    (h : ∀ p ∈ Ω.anchors, p.1 ∈ Z → p.1 ∈ Z') : Ω.reach Z ⊆ Ω.reach Z' := by
  intro η hη
  obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hη
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp hr
  exact Env.mem_reach.mpr ⟨ζ, h _ hb.1 hζ, hr⟩

/-- Killing lifetimes that anchor nothing live keeps `prot`. -/
theorem Env.prot_subset_killSet {Γ : LftCtx} {A : Finset Lifetime} {Ω : Env}
    (hA : ∀ p ∈ Ω.anchors, p.1 ∈ Γ.live → p.1 ∈ (Γ.killSet A).live) :
    Env.prot Γ Ω ⊆ Env.prot (Γ.killSet A) Ω :=
  Env.reach_subset_of_sources hA

/-- `reach` maps along a lifetime substitution sending the sources into the new sources. -/
theorem Env.reach_substLifetimes_of {σ : Lifetime → Lifetime} {Z Z' : Finset Lifetime} {Ω : Env}
    (hZ : ∀ α ∈ Z, σ α ∈ Z') {y : Lifetime} (hy : y ∈ Ω.reach Z) :
    σ y ∈ (Ω.substLifetimes σ).reach Z' := by
  obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hy
  obtain ⟨-, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
  refine Env.mem_reach.mpr ⟨σ ζ, hZ ζ hζ, transGen_map_of (fun a b hab => ?_) ht⟩
  rw [Env.anchorStep_iff, ha]
  exact List.mem_map_of_mem (Env.anchorStep_iff.mp hab)

/-- `prot` maps along a lifetime substitution sending the live lifetimes to live ones. -/
theorem Env.prot_substLifetimes_of {σ : Lifetime → Lifetime} {Γ Γ' : LftCtx} {Ω : Env}
    (hl : ∀ α ∈ Γ.live, σ α ∈ Γ'.live) {y : Lifetime} (hy : y ∈ Env.prot Γ Ω) :
    σ y ∈ Env.prot Γ' (Ω.substLifetimes σ) :=
  Env.reach_substLifetimes_of hl hy

/-- `chain` maps along a lifetime substitution. -/
theorem Env.chain_substLifetimes_of {σ : Lifetime → Lifetime} {Ω : Env} {α₀ ζ : Lifetime}
    (h : ζ ∈ Env.chain Ω α₀) : σ ζ ∈ Env.chain (Ω.substLifetimes σ) (σ α₀) := by
  obtain ⟨hh, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
  refine Env.mem_chain.mpr (transGen_map_of (fun a b hab => ?_) (Env.mem_chain.mp h))
  refine ⟨?_, ?_⟩
  · rw [ha]
    exact List.mem_map_of_mem (f := Prod.map σ σ) hab.1
  · rw [hh]
    exact List.mem_map_of_mem hab.2

/-- `chain` grows with the hidden lifetimes and the anchor pairs. -/
theorem Env.chain_mono {Ω Ω' : Env} (hh : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) (α₀ : Lifetime) :
    Env.chain Ω α₀ ⊆ Env.chain Ω' α₀ := by
  intro ζ h
  exact Env.mem_chain.mpr (transGen_map_of (σ := id) (fun a b hab => ⟨ha _ hab.1, hh _ hab.2⟩)
    (Env.mem_chain.mp h))

/-! ### Glue between `Env.prot`/`Env.chain` and `Env.prot`/`Env.chain` (C2: inline) -/

private theorem Env.prot_subset_of_prot {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : Env.prot Γ Ω ⊆ Env.prot Γ' Ω') : Env.prot Γ Ω ⊆ Env.prot Γ' Ω' := by
  exact h

/-- `prot` on a subset `S` maps into `prot Γ' Ω'` when `prot` does (glue; P3, for the
    outer-pinned carry of the End phase). -/
theorem Env.prot_filter_of_prot {Γ Γ' : LftCtx} {Ω Ω' : Env} {S : Finset Lifetime}
    (h : ∀ y ∈ Env.prot Γ Ω, y ∈ S → y ∈ Env.prot Γ' Ω') :
    ∀ y ∈ Env.prot Γ Ω, y ∈ S → y ∈ Env.prot Γ' Ω' := by
  exact h

private theorem Env.chain_map_of_chain {σ : Lifetime → Lifetime} {Ω Ω' : Env} {α₀ : Lifetime}
    (h : ∀ y ∈ Env.chain Ω α₀, σ y ∈ Env.chain Ω' (σ α₀)) :
    ∀ y ∈ Env.chain Ω α₀, σ y ∈ Env.chain Ω' (σ α₀) := by
  exact h

/-- `prot` shrinks with the anchor pairs (twin: `Env.reach_mono_of_anchors`). For reveals. -/
theorem Env.prot_subset_of_anchors_sub {Γ : LftCtx} {Ω Ω' : Env}
    (ha : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) : Env.prot Γ Ω' ⊆ Env.prot Γ Ω :=
  Env.prot_mono_of_anchors subset_rfl ha


/-- `hidden_pinned` survives killing lifetimes that anchor nothing live (twin:
    `Env.prot_subset_killSet`). -/
theorem Env.HiddenPinned.killSet {Γ : LftCtx} {A : Finset Lifetime} {Ω : Env}
    (hA : ∀ p ∈ Ω.anchors, p.1 ∈ Γ.live → p.1 ∈ (Γ.killSet A).live)
    (h : Env.HiddenPinned Γ Ω) : Env.HiddenPinned (Γ.killSet A) Ω :=
  fun x v hm => (h x v hm).trans (Env.prot_subset_killSet hA)




/-! ### Anchor pairs across environment changes -/

/-- Moving a value out of a place (leaving a value without hidden lifetimes) and pushing it keeps
    the anchor pairs, up to permutation. -/
theorem Env.anchors_movePlace {Ω Ω' : Env} {π : Path} {v nt : Value}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π nt Ω') (hnt : nt.hidden = []) :
    ∀ p, p ∈ (Env.consAnon v Ω').anchors ↔ p ∈ Ω.anchors := by
  intro p
  have h := (hw.anchors_perm hr).mem_iff (a := p)
  rw [Value.anchorList_eq_nil_of_hidden hnt, List.append_nil] at h
  rw [Env.anchors_consAnon, ← h, List.mem_append, List.mem_append, or_comm]

/-- The anchor pairs only depend on the values of the bindings. -/
theorem Env.anchors_of_values_eq {Ω Ω' : Env}
    (heq : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd) : Ω'.anchors = Ω.anchors := by
  have e : ∀ E : Env, E.anchors = (E.bindings.map Prod.snd).flatMap Value.anchorList := by
    intro E
    rw [Env.anchors_eq_flatMap, List.flatMap_map]
  rw [e, e, heq]

/-- A write of a value with the folds of the overwritten one keeps the anchor pairs. -/
theorem EnvWrite.anchors_mem_of_folds {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hfolds : new.folds = old.folds) :
    ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors :=
  hw.anchors_sub hr (by simp only [Value.anchorList, hfolds]; exact List.Subperm.refl _)

/-- A write of a value with the anchor pairs of the overwritten one keeps the anchor pairs,
    both ways. -/
theorem EnvWrite.anchors_iff_of_anchorList {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hal : new.anchorList = old.anchorList) :
    ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := by
  intro p
  have e := (hw.anchors_perm hr).count_eq p
  simp only [List.count_append, hal] at e
  constructor
  · intro hp
    exact List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hp; omega)
  · intro hp
    exact List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hp; omega)

/-- A write of a value with the folds of the overwritten one keeps the anchor pairs, both ways. -/
theorem EnvWrite.anchors_iff_of_folds {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hfolds : new.folds = old.folds) :
    ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors :=
  hw.anchors_iff_of_anchorList hr (by simp only [Value.anchorList, hfolds])

/-- No anchor pair ends at a lifetime hidden by an unanchored fold: the only fold hiding it is
    its own (the hidden lists have no duplicate), which has no anchor. -/
theorem Env.not_anchor_target_of_fold_none {Ω : Env} (hnd : Ω.hidden.Nodup)
    {γs : List Lifetime} (hf : (γs, none) ∈ Ω.folds) {γ : Lifetime} (hγ : γ ∈ γs)
    (z : Lifetime) : (z, γ) ∉ Ω.anchors := by
  intro hz
  obtain ⟨ηs, hf', hη⟩ := Env.mem_anchors.mp hz
  rw [Env.hidden_eq_folds, List.nodup_flatMap] at hnd
  by_cases hne : (ηs, some z) = (γs, none)
  · cases hne
  · have : Std.Symm (Function.onFun List.Disjoint fun f : List Lifetime × Option Lifetime => f.1) :=
      ⟨fun _ _ h => List.disjoint_comm.mp h⟩
    exact List.disjoint_left.mp (hnd.2.forall hf' hf hne) hη hγ

/-- **Chain transport across an unhiding** (twin on `Env.chain`): a chain member of `α₀` still
    hidden in `Ω'` is a chain member there, when the anchor pairs are kept and every hidden
    anchor-pair target stays hidden. -/
theorem Env.chain_of_hidden {Ω Ω' : Env} (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hT : ∀ y z, (y, z) ∈ Ω.anchors → z ∈ Ω.hidden → z ∈ Ω'.hidden)
    {α₀ ζ : Lifetime} (h : ζ ∈ Env.chain Ω α₀) (hζ : ζ ∈ Ω'.hidden) :
    ζ ∈ Env.chain Ω' α₀ := by
  refine Env.mem_chain.mpr ?_
  have hr := Env.mem_chain.mp h
  induction hr using Relation.TransGen.head_induction_on with
  | single hs => exact .single ⟨ha _ hs.1, hζ⟩
  | @head a c hs hrest ih =>
      obtain ⟨b, hcb, -⟩ := Relation.TransGen.head'_iff.mp hrest
      exact .head ⟨ha _ hs.1, hζ⟩ (ih (Env.mem_chain.mpr hrest) (hT a c hs.1 hcb.2))

/-- **A lifetime hidden by an unanchored fold is not protected** (twin on `Env.prot`): the only
    anchor pair that could reach it comes from its own fold (the hidden lists have no duplicate),
    which has no anchor. -/
theorem Env.notMem_prot_of_fold_none {Γ : LftCtx} {Ω : Env} (hnd : Ω.hidden.Nodup)
    {γs : List Lifetime} (hf : (γs, none) ∈ Ω.folds) {γ : Lifetime} (hγ : γ ∈ γs) :
    γ ∉ Env.prot Γ Ω := by
  intro h
  obtain ⟨ζ, -, hr⟩ := Env.mem_reach.mp h
  obtain ⟨z, -, hz⟩ := Relation.TransGen.tail'_iff.mp hr
  exact Env.not_anchor_target_of_fold_none hnd hf hγ z (Env.anchorStep_iff.mp hz)


/-- `Env.notMem_prot_of_fold_none` under `hidden_wf`. -/
theorem Env.HiddenWf.notMem_prot_of_fold_none {Γ Γ₀ : LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ₀ Ω)
    {γs : List Lifetime} (hf : (γs, none) ∈ Ω.folds) {γ : Lifetime} (hγ : γ ∈ γs) :
    γ ∉ Env.prot Γ Ω :=
  Env.notMem_prot_of_fold_none hhw.1 hf hγ

/-- A lifetime that ends no anchor pair is not reached (twin on `Env.prot`). -/
theorem Env.notMem_prot_of_not_target {Γ : LftCtx} {Ω : Env} {a : Lifetime}
    (h : ∀ p ∈ Ω.anchors, p.2 ≠ a) : a ∉ Env.prot Γ Ω := by
  intro hm
  obtain ⟨ζ, -, hr⟩ := Env.mem_reach.mp hm
  obtain ⟨z, -, hz⟩ := Relation.TransGen.tail'_iff.mp hr
  exact h _ (Env.anchorStep_iff.mp hz) rfl


/-- A lifetime that ends no anchor pair has an empty anchor chain (twin on `Env.chain`). -/
theorem Env.notMem_chain_of_not_target {Ω : Env} {a : Lifetime}
    (h : ∀ p ∈ Ω.anchors, p.2 ≠ a) (ζ : Lifetime) : ζ ∉ Env.chain Ω a := by
  intro hm
  obtain ⟨z, -, hz⟩ := Relation.TransGen.tail'_iff.mp (Env.mem_chain.mp hm)
  exact h _ hz.1 rfl



end BorrowCheck.LLBCA

end

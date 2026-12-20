module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenExt
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution


/-!
# P6 for pinnable paths and visible-anchor collapses; the `Γ^Ω` transports of a substitution

Proof-only (`reports/bc3-hcs-design-v16.md` §7, P6; §11.2–§11.3).

* Fold headers along the lifetime maps (`Value.foldInfo_substLifetimes`, `Value.foldInfo_rename`);
  `Value.foldInfo_eq_some` is the only place reading the arity of `Value.adt`.
* Pinnable paths along an injective map (`Env.pinnablePath_substLifetimes_injective`,
  `Env.pinnablePath_rename_injective`) and along a map fixing the hidden lifetimes
  (`Env.pinnablePath_substLifetimes_fixHidden`).
* The fold anchors of L6 (`Env.AnchorPair`) along the maps (`Env.anchorPair_substLifetimes`,
  `Env.anchorPair_rename`), and the visible-anchor collapse along an injective map
  (`Env.VisibleAnchorCollapse.map_injective`) and along a Collapse
  (`Env.VisibleAnchorCollapse.map_fixHidden`).
* The `Γ^Ω` transports that replace the rewrites with `hctxH` of the substitution proof
  (`Sim/Reorg/Substitution.lean`): `LftSubstCompat.hctx`, `Env.hctx_tight_le`,
  `Env.hctx_tight_frozen`, `Env.hctx_tight_live`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Fold headers -/

/-- The image of a fold header along a lifetime map. -/
def infoMap (σ : Lifetime → Lifetime) (i : Bool × List Lifetime × Option Lifetime) :
    Bool × List Lifetime × Option Lifetime :=
  (i.1, i.2.1.map σ, i.2.2.map σ)

theorem Value.foldInfo_eq_some {v : Value} {c : Bool} {ηs : List Lifetime}
    {ζ : Option Lifetime} (h : v.foldInfo = some (c, ηs, ζ)) :
    ∃ T n αs τs vs φ, v = .adt T n c αs τs vs ηs ζ φ := by
  cases v with
  | adt T n c' αs τs vs ηs' ζ' φ =>
      simp only [Value.foldInfo, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨T, n, αs, τs, vs, φ, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | bot | fnPtr | ifThenElse | variants => simp [Value.foldInfo] at h

theorem Value.foldInfo_substLifetimes (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).foldInfo = v.foldInfo.map (infoMap σ) := by
  cases v with
  | adt => simp [Value.substLifetimes, Value.foldInfo, infoMap]
  | bot o =>
      cases o with
      | none => simp [Value.substLifetimes, Value.foldInfo]
      | some => simp [Value.substLifetimes, Value.foldInfo]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.foldInfo]
      | some => simp [Value.foldInfo]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.foldInfo]
      | some => simp [Value.foldInfo]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.substLifetimes, Value.foldInfo]

theorem Value.foldInfo_rename (ρ : Lifetime → Lifetime) (v : Value) :
    (v.rename ρ).foldInfo = v.foldInfo.map (infoMap ρ) := by
  cases v with
  | adt _ _ cons αs =>
      cases cons with
      | true =>
          cases αs with
          | none => simp [Value.rename, Value.foldInfo, infoMap]
          | some => simp [Value.rename, Value.foldInfo, infoMap]
      | false => simp [Value.rename, Value.foldInfo, infoMap]
  | bot o =>
      cases o with
      | none => simp [Value.rename, Value.foldInfo]
      | some => simp [Value.rename, Value.foldInfo]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.rename, Value.foldInfo]
      | some => simp [Value.rename, Value.foldInfo]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.rename, Value.foldInfo]
      | some => simp [Value.rename, Value.foldInfo]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | fnPtr | ifThenElse | variants => simp [Value.rename, Value.foldInfo]

theorem Value.ownHidden_of_foldInfo {v w : Value} {σ : Lifetime → Lifetime}
    (h : w.foldInfo = v.foldInfo.map (infoMap σ)) : w.ownHidden = v.ownHidden.map σ := by
  unfold Value.ownHidden
  rw [h]
  cases v.foldInfo with
  | none => rfl
  | some i => rfl

/-! ### Pinnable paths -/

/-- The pin barriers are kept by a lifetime map that keeps the constructors (`lsubst`,
    `rename`), the folds' own hidden lists being mapped. -/
theorem Value.pinBlocks_of_map {f : Value → Value} {σ : Lifetime → Lifetime}
    (hshape : ∀ v : Value, (f v).PinBlocks (fun _ => False) ↔ v.PinBlocks (fun _ => False))
    (hown : ∀ v : Value, (f v).ownHidden = v.ownHidden.map σ)
    (hbar : ∀ (H : Lifetime → Prop) (v : Value), v.PinBlocks H ↔
      v.PinBlocks (fun _ => False) ∨ ∃ η ∈ v.ownHidden, H η)
    (H : Lifetime → Prop) (v : Value) :
    (f v).PinBlocks H ↔ v.PinBlocks (fun η => H (σ η)) := by
  rw [hbar, hbar _ v, hshape, hown]
  simp only [List.mem_map, exists_exists_and_eq_and]

/-- `PinBlocks` is the barrier test, or a fold whose own hidden list meets `H`. -/
theorem Value.pinBlocks_iff (H : Lifetime → Prop) (v : Value) :
    v.PinBlocks H ↔ v.PinBlocks (fun _ => False) ∨ ∃ η ∈ v.ownHidden, H η := by
  cases v with
  | bot | pinnedMutBorrow | cyclicMutBorrow | cyclicResLoan | virtualMutLoan =>
      simp [Value.PinBlocks]
  | resLoan res =>
      cases res with
      | false => simp [Value.PinBlocks]
      | true => simp [Value.PinBlocks]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | fakeMutLoan
  | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | box | adt | fnPtr | ifThenElse | variants => simp [Value.PinBlocks]

theorem Value.pinBlocks_substLifetimes (σ : Lifetime → Lifetime) (H : Lifetime → Prop)
    (v : Value) : (v.substLifetimes σ).PinBlocks H ↔ v.PinBlocks (fun η => H (σ η)) := by
  refine Value.pinBlocks_of_map (f := Value.substLifetimes σ) (fun v => ?_)
    (fun v => Value.ownHidden_of_foldInfo (Value.foldInfo_substLifetimes σ v))
    Value.pinBlocks_iff H v
  cases v with
  | bot o =>
      cases o with
      | none => simp [Value.PinBlocks, Value.substLifetimes]
      | some => simp [Value.PinBlocks, Value.substLifetimes]
  | resLoan res =>
      cases res with
      | false => simp [Value.PinBlocks, Value.substLifetimes]
      | true => simp [Value.PinBlocks, Value.substLifetimes]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.PinBlocks]
      | some => simp [Value.PinBlocks]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.PinBlocks]
      | some => simp [Value.PinBlocks]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
  | adt | fnPtr | ifThenElse | variants => simp [Value.PinBlocks, Value.substLifetimes]

theorem Value.pinBlocks_rename (ρ : Lifetime → Lifetime) (H : Lifetime → Prop)
    (v : Value) : (v.rename ρ).PinBlocks H ↔ v.PinBlocks (fun η => H (ρ η)) := by
  refine Value.pinBlocks_of_map (f := Value.rename ρ) (fun v => ?_)
    (fun v => Value.ownHidden_of_foldInfo (Value.foldInfo_rename ρ v))
    Value.pinBlocks_iff H v
  cases v with
  | bot o =>
      cases o with
      | none => simp [Value.PinBlocks, Value.rename]
      | some => simp [Value.PinBlocks, Value.rename]
  | resLoan res =>
      cases res with
      | false => simp [Value.PinBlocks, Value.rename]
      | true => simp [Value.PinBlocks, Value.rename]
  | adt _ _ cons αs =>
      cases cons with
      | true =>
          cases αs with
          | none => simp [Value.PinBlocks, Value.rename]
          | some => simp [Value.PinBlocks, Value.rename]
      | false => simp [Value.PinBlocks, Value.rename]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.PinBlocks, Value.rename]
      | some => simp [Value.PinBlocks, Value.rename]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.PinBlocks, Value.rename]
      | some => simp [Value.PinBlocks, Value.rename]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
  | fnPtr | ifThenElse | variants => simp [Value.PinBlocks, Value.rename]

theorem Read.rename_inv (ρ : Lifetime → Lifetime) :
    ∀ (P : PathElems) {v w : Value}, Read (v.rename ρ) P w →
      ∃ w₀, Read v P w₀ ∧ w₀.rename ρ = w := by
  intro P
  induction P with
  | nil =>
      intro v w h
      exact ⟨v, .base rfl rfl, (Read.det h (.base rfl rfl)).symm⟩
  | cons e P ih =>
      intro v w h
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      rw [Value.childAt_rename] at hc
      obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.mp hc
      obtain ⟨w₀, hw₀, rfl⟩ := ih hr
      exact ⟨w₀, Read.cons_iff.mpr ⟨c₀, hc₀, hw₀⟩, rfl⟩

/-- Pinnable paths along a map of the bindings that maps reads both ways and transforms the pin
    tests by `H ↦ H'`. -/
theorem Env.pinnablePath_of_map {f : Value → Value} {Ω Ω' : Env} {α₀ α₀' : Lifetime}
    (hb : Ω'.bindings = Ω.bindings.map (fun p => (p.1, f p.2)))
    (hread : ∀ {v w P}, Read v P w → Read (f v) P (f w))
    (hinv : ∀ {v w' P}, Read (f v) P w' → ∃ w, Read v P w ∧ f w = w')
    (hblock : ∀ w, (f w).PinBlocks (fun η => η = α₀' ∨ η ∈ Ω'.chain α₀') ↔
      w.PinBlocks (fun η => η = α₀ ∨ η ∈ Ω.chain α₀)) (π : Path) :
    Ω'.PinnablePath α₀' π ↔ Ω.PinnablePath α₀ π := by
  unfold Env.PinnablePath
  rw [hb, List.getElem?_map]
  constructor
  · rintro ⟨x, root', hget, hall⟩
    obtain ⟨⟨b, root⟩, hget₀, he⟩ := Option.map_eq_some_iff.mp hget
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨x, root, hget₀, fun P₁ e P₂ w hP hr hblk => ?_⟩
    exact hall P₁ e P₂ (f w) hP (hread hr) ((hblock w).mpr hblk)
  · rintro ⟨x, root, hget, hall⟩
    refine ⟨x, f root, by rw [hget]; rfl, fun P₁ e P₂ w' hP hr hblk => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hinv hr
    exact hall P₁ e P₂ w hP hw ((hblock w).mp hblk)

/-- **Pinnable paths along an injective substitution** (RenameHidden, injective Subst). -/
theorem Env.pinnablePath_substLifetimes_injective {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) (Ω : Env) (α₀ : Lifetime) (π : Path) :
    (Ω.substLifetimes σ).PinnablePath (σ α₀) π ↔ Ω.PinnablePath α₀ π := by
  obtain ⟨hh, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
  refine Env.pinnablePath_of_map (Env.bindings_substLifetimes' σ Ω)
    (fun h => Read.substLifetimes σ h) (fun h => Read.substLifetimes_inv σ _ h) (fun w => ?_) π
  rw [Value.pinBlocks_substLifetimes, Env.chain_map_injective hinj hh ha]
  simp only [Finset.mem_image, hinj.eq_iff]
  constructor
  · intro h
    exact (Value.pinBlocks_iff _ w).mpr (((Value.pinBlocks_iff _ w).mp h).imp id
      fun ⟨η, hη, hH⟩ => ⟨η, hη, hH.imp id fun ⟨y, hy, he⟩ => he ▸ hy⟩)
  · intro h
    exact (Value.pinBlocks_iff _ w).mpr (((Value.pinBlocks_iff _ w).mp h).imp id
      fun ⟨η, hη, hH⟩ => ⟨η, hη, hH.imp id fun hy => ⟨η, hy, rfl⟩⟩)

/-- **Pinnable paths along an injective renaming** (the reveal `ρ`, Reorg-RenameHidden). -/
theorem Env.pinnablePath_rename_injective {ρ : Lifetime → Lifetime}
    (hinj : Function.Injective ρ) (Ω : Env) (α₀ : Lifetime) (π : Path) :
    (Ω.rename ρ).PinnablePath (ρ α₀) π ↔ Ω.PinnablePath α₀ π := by
  obtain ⟨hh, ha⟩ := Env.hidden_anchors_rename ρ Ω
  refine Env.pinnablePath_of_map (Env.bindings_rename ρ Ω)
    (fun h => Read.rename ρ h) (fun h => Read.rename_inv ρ _ h) (fun w => ?_) π
  rw [Value.pinBlocks_rename, Env.chain_map_injective hinj hh ha]
  simp only [Finset.mem_image, hinj.eq_iff]
  constructor
  · intro h
    exact (Value.pinBlocks_iff _ w).mpr (((Value.pinBlocks_iff _ w).mp h).imp id
      fun ⟨η, hη, hH⟩ => ⟨η, hη, hH.imp id fun ⟨y, hy, he⟩ => he ▸ hy⟩)
  · intro h
    exact (Value.pinBlocks_iff _ w).mpr (((Value.pinBlocks_iff _ w).mp h).imp id
      fun ⟨η, hη, hH⟩ => ⟨η, hη, hH.imp id fun hy => ⟨η, hy, rfl⟩⟩)

/-- The own hidden list of a value of `Ω` is hidden in `Ω`. -/
theorem Env.ownHidden_mem_hidden {Ω : Env} {i : Nat} {b : BC.Binder} {root w : Value}
    {P : PathElems} (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root P w) {η : Lifetime}
    (hη : η ∈ w.ownHidden) : η ∈ Ω.hidden := by
  have hw : η ∈ w.hidden := by
    unfold Value.ownHidden at hη
    cases hfi : w.foldInfo with
    | none => simp [hfi] at hη
    | some i =>
        obtain ⟨c, ηs, ζ⟩ := i
        rw [hfi] at hη
        obtain ⟨T, n, αs, τs, vs, φ, rfl⟩ := Value.foldInfo_eq_some hfi
        simp [Value.hidden, hη]
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact EnvRead.hidden_subset (EnvRead.base (π := ⟨i, P⟩) hl hr) η hw

/-- **Pinnable paths along a substitution fixing the hidden lifetimes and mapping no other
    lifetime onto one** (Collapse, Subst of visible lifetimes): the pin tests read only hidden
    lifetimes. -/
theorem Env.pinnablePath_substLifetimes_fixHidden {σ : Lifetime → Lifetime} {Ω : Env}
    (hfix : ∀ x ∈ Ω.hidden, σ x = x) (hpre : ∀ x, σ x ∈ Ω.hidden → x ∈ Ω.hidden)
    (α₀ : Lifetime) (π : Path) :
    (Ω.substLifetimes σ).PinnablePath (σ α₀) π ↔ Ω.PinnablePath α₀ π := by
  obtain ⟨hh, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
  have hchain := Env.chain_map_fixHidden hfix hpre hh ha
  -- the pin tests only read hidden lifetimes, on which the two tests agree
  have hagree : ∀ η ∈ Ω.hidden, (σ η = σ α₀ ∨ σ η ∈ Ω.chain (σ α₀)) ↔
      (η = α₀ ∨ η ∈ Ω.chain α₀) := by
    intro η hη
    rw [hfix η hη]
    by_cases hα : α₀ ∈ Ω.hidden
    · rw [hfix α₀ hα]
    · have hσα : σ α₀ ∉ Ω.hidden := fun h => hα (hpre α₀ h)
      have hnone : ∀ a, a ∉ Ω.hidden → ∀ x, x ∉ Ω.chain a := by
        intro a ha' x hx
        obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.mp (Env.mem_chain.mp hx)
        exact ha' (Env.mem_hidden_of_mem_anchors hb.1)
      have h₁ : η ≠ α₀ := fun he => hα (he ▸ hη)
      have h₂ : η ≠ σ α₀ := fun he => hσα (he ▸ hη)
      simp only [h₁, h₂, false_or]
      exact ⟨fun h => absurd h (hnone _ hσα η), fun h => absurd h (hnone _ hα η)⟩
  constructor
  · rintro ⟨x, root', hget, hall⟩
    rw [Env.bindings_substLifetimes', List.getElem?_map] at hget
    obtain ⟨⟨b, root⟩, hget₀, he⟩ := Option.map_eq_some_iff.mp hget
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨x, root, hget₀, fun P₁ e P₂ w hP hr hblk => ?_⟩
    refine hall P₁ e P₂ (w.substLifetimes σ) hP (Read.substLifetimes σ hr) ?_
    rw [Value.pinBlocks_substLifetimes, hchain, Value.pinBlocks_iff]
    rw [Value.pinBlocks_iff] at hblk
    exact hblk.imp id fun ⟨η, hη, hH⟩ =>
      ⟨η, hη, (hagree η (Env.ownHidden_mem_hidden hget₀ hr hη)).mpr hH⟩
  · rintro ⟨x, root, hget, hall⟩
    refine ⟨x, root.substLifetimes σ, by
      rw [Env.bindings_substLifetimes', List.getElem?_map, hget]; rfl, ?_⟩
    intro P₁ e P₂ w' hP hr hblk
    obtain ⟨w, hw, rfl⟩ := Read.substLifetimes_inv σ _ hr
    refine hall P₁ e P₂ w hP hw ?_
    rw [Value.pinBlocks_substLifetimes, hchain, Value.pinBlocks_iff] at hblk
    rw [Value.pinBlocks_iff]
    exact hblk.imp id fun ⟨η, hη, hH⟩ =>
      ⟨η, hη, (hagree η (Env.ownHidden_mem_hidden hget hw hη)).mp hH⟩

/-! ### The fold anchors of L6 and the visible-anchor collapse -/

theorem Env.anchorPair_iff {Ω : Env} {ζ η : Lifetime} :
    Env.AnchorPair Ω ζ η ↔
      ∃ π w ηs, EnvRead Ω π w ∧ w.foldInfo = some (false, ηs, some ζ) ∧ η ∈ ηs := by
  constructor
  · rintro ⟨π, T, n, αs, τs, vs, ηs, φ, hr, hη⟩
    exact ⟨π, _, ηs, hr, by simp [Value.foldInfo], hη⟩
  · rintro ⟨π, w, ηs, hr, hfi, hη⟩
    obtain ⟨T, n, αs, τs, vs, φ, rfl⟩ := Value.foldInfo_eq_some hfi
    exact ⟨π, T, n, αs, τs, vs, ηs, φ, hr, hη⟩

/-- The lifetime a fold anchor relates its anchor to is hidden. -/
theorem Env.anchorPair_mem_hidden {Ω : Env} {ζ η : Lifetime} (h : Env.AnchorPair Ω ζ η) :
    η ∈ Ω.hidden := by
  obtain ⟨π, T, n, αs, τs, vs, ηs, φ, hr, hη⟩ := h
  exact EnvRead.hidden_subset hr η (by simp [Value.hidden, hη])

/-- The fold anchors along a map of the environment's values that maps reads both ways and fold
    headers. -/
theorem Env.anchorPair_of_map {f : Value → Value} {σ : Lifetime → Lifetime} {Ω Ω' : Env}
    (hread : ∀ {π w}, EnvRead Ω π w → EnvRead Ω' π (f w))
    (hinv : ∀ {π w'}, EnvRead Ω' π w' → ∃ w, EnvRead Ω π w ∧ f w = w')
    (hfi : ∀ w, (f w).foldInfo = w.foldInfo.map (infoMap σ)) (a b : Lifetime) :
    Env.AnchorPair Ω' a b ↔ ∃ x y, σ x = a ∧ σ y = b ∧ Env.AnchorPair Ω x y := by
  rw [Env.anchorPair_iff]
  constructor
  · rintro ⟨π, w', ηs', hr, hf, hη⟩
    obtain ⟨w, hw, rfl⟩ := hinv hr
    rw [hfi] at hf
    obtain ⟨⟨c, ηs, ζ⟩, hf₀, he⟩ := Option.map_eq_some_iff.mp hf
    simp only [infoMap, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, hζ⟩ := he
    obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.mp hζ
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hη
    exact ⟨x, y, rfl, rfl, Env.anchorPair_iff.mpr ⟨π, w, ηs, hw, hf₀, hy⟩⟩
  · rintro ⟨x, y, rfl, rfl, h⟩
    obtain ⟨π, w, ηs, hr, hf, hy⟩ := Env.anchorPair_iff.mp h
    refine ⟨π, f w, ηs.map σ, hread hr, ?_, List.mem_map_of_mem hy⟩
    rw [hfi, hf]
    rfl

theorem Env.anchorPair_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) (a b : Lifetime) :
    Env.AnchorPair (Ω.substLifetimes σ) a b ↔
      ∃ x y, σ x = a ∧ σ y = b ∧ Env.AnchorPair Ω x y :=
  Env.anchorPair_of_map (fun h => EnvRead.substLifetimes σ h)
    (fun h => EnvRead.substLifetimes_inv σ h) (Value.foldInfo_substLifetimes σ) a b

theorem EnvRead.rename_inv (ρ : Lifetime → Lifetime) {Ω : Env} {π : Path} {w : Value}
    (h : EnvRead (Ω.rename ρ) π w) : ∃ w₀, EnvRead Ω π w₀ ∧ w₀.rename ρ = w := by
  cases h with
  | base hlook hread =>
      unfold Env.lookup at hlook
      rw [Env.bindings_rename, List.getElem?_map] at hlook
      obtain ⟨⟨b, v⟩, hp, he⟩ := Option.map_eq_some_iff.mp (Option.map_map _ _ _ ▸ hlook)
      obtain ⟨w₀, hw₀, rfl⟩ := Read.rename_inv ρ _ (he ▸ hread)
      exact ⟨w₀, .base (by simp [Env.lookup, hp]) hw₀, rfl⟩

theorem Env.anchorPair_rename (ρ : Lifetime → Lifetime) (Ω : Env) (a b : Lifetime) :
    Env.AnchorPair (Ω.rename ρ) a b ↔ ∃ x y, ρ x = a ∧ ρ y = b ∧ Env.AnchorPair Ω x y :=
  Env.anchorPair_of_map (fun h => EnvRead.rename ρ h) (fun h => EnvRead.rename_inv ρ h)
    (Value.foldInfo_rename ρ) a b

/-- **The visible-anchor collapse along an injective map** (RenameHidden, the reveal, injective
    Subst): the conjugate of a collapse of `(Γ, Ω)` is a collapse of the images. -/
theorem Env.VisibleAnchorCollapse.map_injective {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) {Γ : BC.LftCtx} {Ω Ω' : Env} {ρ : Lifetime → Lifetime}
    (hAP : ∀ a b, Env.AnchorPair Ω' a b ↔ ∃ x y, σ x = a ∧ σ y = b ∧ Env.AnchorPair Ω x y)
    (hh : Ω'.hidden = Ω.hidden.map σ) (h : Env.VisibleAnchorCollapse ρ Γ Ω) :
    ∃ ρ', Env.VisibleAnchorCollapse ρ' (Γ.substLifetimes σ) Ω' ∧ ∀ x, ρ' (σ x) = σ (ρ x) := by
  classical
  let ρ' : Lifetime → Lifetime := fun y => if hy : ∃ x, σ x = y then σ (ρ hy.choose) else y
  have hρ' : ∀ x, ρ' (σ x) = σ (ρ x) := by
    intro x
    have hy : ∃ x', σ x' = σ x := ⟨x, rfl⟩
    simp only [ρ', dif_pos hy, hinj hy.choose_spec]
  have hlive : ∀ y, y ∈ (Γ.substLifetimes σ).live ↔ ∃ x ∈ Γ.live, σ x = y := by
    intro y
    change y ∈ Γ.live.image σ ↔ _
    rw [Finset.mem_image]
  have hreach : ∀ y, (∃ ζ ∈ (Γ.substLifetimes σ).live,
      Relation.TransGen (Env.AnchorPair Ω') ζ (σ y)) ↔
      ∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ y := by
    intro y
    constructor
    · rintro ⟨ζ', hζ', ht⟩
      obtain ⟨z, hz, rfl⟩ := (hlive ζ').mp hζ'
      obtain ⟨x, y', hx, hy', ht'⟩ := transGen_map_injective hinj hAP ht
      obtain rfl := hinj hx
      obtain rfl := hinj hy'
      exact ⟨x, hz, ht'⟩
    · rintro ⟨ζ, hζ, ht⟩
      exact ⟨σ ζ, (hlive _).mpr ⟨ζ, hζ, rfl⟩,
        transGen_map_of (fun x y h => (hAP _ _).mpr ⟨x, y, rfl, rfl, h⟩) ht⟩
  refine ⟨ρ', fun η' => ⟨fun hr => ?_, fun hn => ?_⟩, hρ'⟩
  · obtain ⟨ζ', hζ', ht⟩ := hr
    obtain ⟨x, y, -, rfl, -⟩ := transGen_map_injective hinj hAP ht
    obtain ⟨hl, hnh, hty⟩ := (h y).1 ((hreach y).mp ⟨ζ', hζ', ht⟩)
    rw [hρ']
    refine ⟨(hlive _).mpr ⟨_, hl, rfl⟩, fun hm => hnh ?_,
      transGen_map_of (fun x y h => (hAP _ _).mpr ⟨x, y, rfl, rfl, h⟩) hty⟩
    rw [hh] at hm
    obtain ⟨z, hz, he⟩ := List.mem_map.mp hm
    exact hinj he ▸ hz
  · by_cases hy : ∃ x, σ x = η'
    · obtain ⟨y, rfl⟩ := hy
      rw [hρ', (h y).2 fun hr => hn ((hreach y).mpr hr)]
    · simp only [ρ', dif_neg hy]

/-- Reachability along a map fixing the targets of a relation. -/
theorem transGen_map_fixTargets {σ : Lifetime → Lifetime} {R R' : Lifetime → Lifetime → Prop}
    {p : Lifetime → Prop} (htgt : ∀ x y, R x y → p y) (hfix : ∀ x, p x → σ x = x)
    (hpre : ∀ x, p (σ x) → p x) (hR : ∀ a b, R' a b ↔ ∃ x, σ x = a ∧ R x b) {a b : Lifetime} :
    Relation.TransGen R' a b ↔ ∃ x, σ x = a ∧ Relation.TransGen R x b := by
  constructor
  · intro h
    induction h with
    | single h =>
        obtain ⟨x, rfl, h'⟩ := (hR _ _).mp h
        exact ⟨x, rfl, .single h'⟩
    | @tail c b _ h ih =>
        obtain ⟨x, rfl, ht⟩ := ih
        obtain ⟨x', hx', h'⟩ := (hR _ _).mp h
        have hc : p c := by
          cases ht with
          | single h => exact htgt _ _ h
          | tail _ h => exact htgt _ _ h
        obtain rfl : x' = c := (hfix x' (hpre x' (hx' ▸ hc))).symm.trans hx'
        exact ⟨x, rfl, .tail ht h'⟩
  · rintro ⟨x, rfl, h⟩
    induction h with
    | single h => exact .single ((hR _ _).mpr ⟨_, rfl, h⟩)
    | @tail c b ht h ih =>
        have hc : p c := by
          cases ht with
          | single h => exact htgt _ _ h
          | tail _ h => exact htgt _ _ h
        exact .tail ih ((hR _ _).mpr ⟨c, hfix c hc, h⟩)

/-- **The visible-anchor collapse along a Collapse** (or a Subst fixing the hidden lifetimes),
    from a live set saturated for the map (`Γ ⊢ α = β`): the image of the collapse on the reached
    lifetimes, the identity elsewhere. -/
theorem Env.VisibleAnchorCollapse.map_fixHidden {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    {Ω : Env} {ρ : Lifetime → Lifetime} (hfix : ∀ x ∈ Ω.hidden, σ x = x)
    (hpre : ∀ x, σ x ∈ Ω.hidden → x ∈ Ω.hidden)
    (hsat : ∀ x, σ x ∈ Γ.live.image σ → x ∈ Γ.live) (h : Env.VisibleAnchorCollapse ρ Γ Ω) :
    ∃ ρ', Env.VisibleAnchorCollapse ρ' (Γ.substLifetimes σ) (Ω.substLifetimes σ) ∧
      ∀ η, (∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ η) → ρ' η = σ (ρ η) := by
  classical
  have hR : ∀ a b, Env.AnchorPair (Ω.substLifetimes σ) a b ↔ ∃ x, σ x = a ∧ Env.AnchorPair Ω x b := by
    intro a b
    rw [Env.anchorPair_substLifetimes]
    constructor
    · rintro ⟨x, y, rfl, rfl, hp⟩
      exact ⟨x, rfl, by rwa [hfix y (Env.anchorPair_mem_hidden hp)]⟩
    · rintro ⟨x, rfl, hp⟩
      exact ⟨x, b, rfl, hfix b (Env.anchorPair_mem_hidden hp), hp⟩
  have htg := fun {a b : Lifetime} => transGen_map_fixTargets (p := (· ∈ Ω.hidden))
    (fun x y hp => Env.anchorPair_mem_hidden hp) hfix hpre hR (a := a) (b := b)
  have hreach : ∀ η, (∃ ζ ∈ (Γ.substLifetimes σ).live,
      Relation.TransGen (Env.AnchorPair (Ω.substLifetimes σ)) ζ η) ↔
      ∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ η := by
    intro η
    constructor
    · rintro ⟨ζ', hζ', ht⟩
      obtain ⟨x, rfl, ht'⟩ := htg.mp ht
      exact ⟨x, hsat x hζ', ht'⟩
    · rintro ⟨ζ, hζ, ht⟩
      exact ⟨σ ζ, Finset.mem_image_of_mem σ hζ, htg.mpr ⟨ζ, rfl, ht⟩⟩
  let ρ' : Lifetime → Lifetime := fun η =>
    if ∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ η then σ (ρ η) else η
  have hhid : ∀ x, x ∈ (Ω.substLifetimes σ).hidden ↔ x ∈ Ω.hidden := by
    intro x
    rw [(Env.hidden_anchors_substLifetimes σ Ω).1, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [hfix y hy]
    · intro hx
      exact ⟨x, hx, hfix x hx⟩
  refine ⟨ρ', fun η => ⟨fun hr => ?_, fun hn => ?_⟩, fun η hr => by simp only [ρ', if_pos hr]⟩
  · have hr₀ := (hreach η).mp hr
    obtain ⟨hl, hnh, hty⟩ := (h η).1 hr₀
    simp only [ρ', if_pos hr₀]
    exact ⟨Finset.mem_image_of_mem σ hl, fun hm => hnh (hpre _ ((hhid _).mp hm)),
      htg.mpr ⟨ρ η, rfl, hty⟩⟩
  · have hn₀ : ¬ ∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ η :=
      fun hr => hn ((hreach η).mpr hr)
    simp only [ρ', if_neg hn₀]

/-! ### `Γ^Ω` across a substitution (the 17 `hctxH` sites of `Sim/Reorg/Substitution.lean`) -/

/-- A substitution compatible with `Γ ∪ {hidden(Ω), ∅}` is compatible with `Γ^Ω`: the same live
    lifetimes, more constraints. -/
theorem LftSubstCompat.hctx {σ : Lifetime → Lifetime} {Γ : BC.LftCtx} {Ω : Env}
    (hc : LftSubstCompat σ (Γ.extend Ω.hidden [])) : LftSubstCompat σ (Env.hctx Γ Ω) where
  live := fun a b hab hb => (Env.hctx_live_iff Γ Ω a).mpr
    (hc.live a b hab ((Env.hctx_live_iff Γ Ω b).mp hb))
  lftLe := fun a b hab => (Env.extend_le_hctx Γ Ω).lftLe (hc.lftLe a b hab)

theorem Env.hctx_tight_live {σ : Lifetime → Lifetime} {Γ : BC.LftCtx} {Ω : Env}
    (hc : LftSubstCompat σ (Env.hctx Γ Ω)) (hcΓ : LftSubstCompat σ Γ) (x : Lifetime) :
    x ∈ (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc).live ↔
      x ∈ (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)).live := by
  rw [hc.tight_eq, hcΓ.tight_eq]
  change x ∈ (Γ.live ∪ Ω.hidden.toFinset).image σ ↔
    x ∈ Γ.live.image σ ∪ (Ω.substLifetimes σ).hidden.toFinset
  rw [(Env.hidden_anchors_substLifetimes σ Ω).1, Finset.image_union, Finset.mem_union,
    Finset.mem_union, List.mem_toFinset, List.mem_map]
  simp only [Finset.mem_image, List.mem_toFinset]

/-- **The `Ctx.Le` replacing `rw [hctxH]`**: the tight image of `Γ^Ω` weakens
    `σ(Γ)^σ(Ω)`. -/
theorem Env.hctx_tight_le {σ : Lifetime → Lifetime} {Γ : BC.LftCtx} {Ω : Env}
    (hc : LftSubstCompat σ (Env.hctx Γ Ω)) (hcΓ : LftSubstCompat σ Γ)
    (hnh : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      σ c.longer ∉ (Ω.substLifetimes σ).hidden) :
    BC.Ctx.Le (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc)
      (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)) := by
  rw [hc.tight_eq, hcΓ.tight_eq]
  exact Env.hctx_substLifetimes_le σ Γ Ω hnh

/-- The frozen lifetimes of the tight image of `Γ^Ω` are frozen in `σ(Γ)^σ(Ω)`. -/
theorem Env.hctx_tight_frozen {σ : Lifetime → Lifetime} {Γ : BC.LftCtx} {Ω : Env}
    (hc : LftSubstCompat σ (Env.hctx Γ Ω)) (hcΓ : LftSubstCompat σ Γ) :
    (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc).frozen ⊆
      (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)).frozen := by
  rw [hc.tight_eq, hcΓ.tight_eq]
  intro x hx
  change x ∈ (Γ.frozen ∪ Env.frz Γ Ω).image σ at hx
  change x ∈ Γ.frozen.image σ ∪ Env.frz (Γ.substLifetimes σ) (Ω.substLifetimes σ)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  rcases Finset.mem_union.mp hy with hy | hy
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem σ hy)
  · refine Finset.mem_union_right _ (Env.mem_reach.mpr ?_)
    obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hy
    obtain ⟨-, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
    refine ⟨σ ζ, Finset.mem_image_of_mem σ hζ, transGen_map_of (fun a b hab => ?_) ht⟩
    rw [Env.anchorStep_iff, ha]
    exact List.mem_map_of_mem (Env.anchorStep_iff.mp hab)

/-- **Local well-formedness across a substitution, in `Γ^Ω`** (the `bindingsWf` site): the
    three side conditions of `Value.WellFormed.mono` (`Ctx.Le`, frozen inclusion, nothing dies),
    and the hidden lifetimes stay live. -/
theorem Value.WellFormed.hctx_tight {D : BC.DeclCtx} {Δ : TyVarCtx} {σ : Lifetime → Lifetime}
    {Γ : BC.LftCtx} {Ω : Env} (hD : D.WellFormed) (hc : LftSubstCompat σ (Env.hctx Γ Ω))
    (hcΓ : LftSubstCompat σ Γ)
    (hnh : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      σ c.longer ∉ (Ω.substLifetimes σ).hidden)
    {Α : BC.LftSet} {ad : Bool} {v : Value}
    (h : v.WellFormed D Δ (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc) Α ad) :
    v.WellFormed D Δ (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)) Α ad :=
  h.mono hD (Env.hctx_tight_le hc hcΓ hnh) (Env.hctx_tight_frozen hc hcΓ)
    (fun _ α hd => by
      cases hd with
      | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
      | dead hdeq hn => cases hdeq; exact .dead rfl fun hl => hn ((Env.hctx_tight_live hc hcΓ _).mp hl))
    (fun η _ hl => (Env.hctx_tight_live hc hcΓ η).mp hl)

end BorrowCheck.LLBCA

end

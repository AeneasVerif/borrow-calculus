/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstMixedPol — renaming the mixed judgements along a
  compatible renaming that may merge lifetimes (`LftSubstCompat`, spec § 6 PS-8), at every
  polarity: the protection context `Γ_b` of `+Γ_b`, `±Γ_b` and `−Γ_b` is renamed too.
-/
module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.Tactics.PolarityCirc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstExtend
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstFnPtr
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Monotonicity
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.BC.Proofs.Path
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.LayoutEquivalent
public import BorrowCheck.BC.Proofs.LayoutEquivalentCapabilities
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.EraseHidden
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ProtectedSubst

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

/-- Renaming a context restricted to `G` is stronger than restricting the renamed context to
    the renamed set: the leaf context of a renamed mixed derivation. -/
theorem BC.LftCtx.substLifetimesTight_killSet_le (σ : Lifetime → Lifetime) (Γ : BC.LftCtx)
    [hc : LftSubstCompat σ Γ] (G : Finset Lifetime) :
    BC.Ctx.Le (BC.LftCtx.substLifetimesTight σ (Γ.killSet G) (hc := hc.killSet G))
      ((BC.LftCtx.substLifetimesTight σ Γ).killSet (G.image σ)) := by
  classical
  constructor
  · intro c hcmem
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hcmem
    obtain ⟨hc₀Γ, hnot⟩ := Finset.mem_filter.mp hc₀
    apply BC.LftLe.assum
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c₀, hc₀Γ, rfl⟩, ?_⟩
    rintro ⟨g', hg', hle⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
    refine hnot ⟨g, hg, ?_⟩
    rcases hle with hle | hle
    · exact Or.inl (BC.LftLe.substLifetimesTight_inv hle)
    · exact Or.inr (BC.LftLe.substLifetimesTight_inv hle)
  · intro x hx
    apply BC.LftDead.mem
    intro hlive
    apply hx
    obtain ⟨hxlive, hnot⟩ := Finset.mem_filter.mp hlive
    obtain ⟨⟨γ, -, hσγ⟩, hall⟩ := (BC.LftCtx.mem_substSet _ _ _).mp hxlive
    have hkill : ∀ δ, σ δ = x → δ ∈ (Γ.killSet G).live := by
      intro δ hδ
      refine Finset.mem_filter.mpr ⟨hall δ hδ, fun ⟨g, hg, hle⟩ =>
        hnot ⟨σ g, Finset.mem_image_of_mem σ hg, ?_⟩⟩
      have h' := BC.LftLe.substLifetimesTight σ (Γ := Γ) hle
      rw [Option.map_some, Option.map_some, hδ] at h'
      exact h'
    exact (BC.LftCtx.mem_substSet _ _ _).mpr ⟨⟨γ, hkill γ hσγ, hσγ⟩, hkill⟩

/-! ### Mixed judgements under a lifetime substitution

  The `substLifetimesTight` analogue of `Ghost/MixedRename` (whose permutations are the
  injective case): the lifetime skeleton is substituted in the tight image of `Γ`, the ghost
  set is mapped by `σ`, and a function-pointer leaf, a BC derivation in `kill(Γ, G)`, is
  substituted by `BC.substLifetimesBlock` and weakened along
  `BC.LftCtx.substLifetimesTight_killSet_le`. -/


/-- The renaming of a polarity along a compatible renaming `σ`: `∘` is kept, and the protection
    context `Γ_b` of `+Γ_b`, `±Γ_b` and `−Γ_b`, compatible with `σ`, becomes any LLBCα context
    whose BC context is `σ(Γ_b)`. Proof-only. -/
def Polarity.SubstRel (σ : BC.Lifetime → BC.Lifetime) : Polarity → Polarity → Prop
  | .circ, ε' => ε' = .circ
  | .pos Γ_b, ε' => ∃ (Γ_b' : LLBCA.LftCtx) (hb : LftSubstCompat σ Γ_b.toLftCtx), ε' = .pos Γ_b' ∧
      Γ_b'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ_b.toLftCtx (hc := hb) ∧
      ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_b'.anchors
  | .pm Γ_b, ε' => ∃ (Γ_b' : LLBCA.LftCtx) (hb : LftSubstCompat σ Γ_b.toLftCtx), ε' = .pm Γ_b' ∧
      Γ_b'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ_b.toLftCtx (hc := hb) ∧
      ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_b'.anchors
  | .neg Γ_b, ε' => ∃ (Γ_b' : LLBCA.LftCtx) (hb : LftSubstCompat σ Γ_b.toLftCtx), ε' = .neg Γ_b' ∧
      Γ_b'.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ_b.toLftCtx (hc := hb) ∧
      ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → (σ g, σ r) ∈ Γ_b'.anchors

theorem BC.LftCtx.mem_lifetimes_substLifetimes {σ : BC.Lifetime → BC.Lifetime} {Γ : BC.LftCtx}
    {x : BC.Lifetime} (hx : x ∈ (Γ.substLifetimes σ).lifetimes) : x ∈ Γ.lifetimes.image σ := by
  simp only [BC.LftCtx.lifetimes, Finset.image_union, Finset.mem_union] at hx ⊢
  rcases hx with (hx | hx) | hx
  · exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr hx)
  · right
    have h : x ∈ BC.LftConstraint.lifetimes
        (Γ.constraints.image (BC.LftConstraint.substLifetimes σ)) := hx
    rwa [lftConstraint_lifetimes_image] at h

/-- **The renaming of a `-FnPtr-Pos` opening** along a compatible renaming `σ`: an extension `σ'`
    of `σ` (agreeing with it on the pointers, the protection context and `G`) sends the binders
    `β⃗` to binders fresh for the renamed premises, is compatible with the opened context and
    with `Γ_b`, and renames both as `σ` does (`LftSubstCompat.fnPtr_renaming_to`). -/
theorem LftSubstCompat.fnPtrPos_tight {Γ Γn Γ_b Γ_bn : LLBCA.LftCtx} {G : Finset BC.Lifetime}
    {σ : BC.Lifetime → BC.Lifetime} [hc : LftSubstCompat σ Γ.toLftCtx]
    (hb : LftSubstCompat σ Γ_b.toLftCtx)
    (hΓn : Γn.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ.toLftCtx)
    (hbn : Γ_bn.toLftCtx = BC.LftCtx.substLifetimesTight σ Γ_b.toLftCtx (hc := hb))
    {n : Nat} {C C' : List BC.LftVarConstraint} {τs τs' : List BC.Value} {τ τ' : BC.Value}
    {βs : List BC.Lifetime}
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ Γ_b.lifetimes ∪ G ∪
      (BC.Value.fnPtr n C τs τ).allLifetimes ∪ (BC.Value.fnPtr n C' τs' τ').allLifetimes)) :
    ∃ σ' : BC.Lifetime → BC.Lifetime,
      BC.Fresh n (βs.map σ') (Γn.lifetimes ∪ Γ_bn.lifetimes ∪ G.image σ' ∪
        ((BC.Value.fnPtr n C τs τ).substLifetimes σ').allLifetimes ∪
        ((BC.Value.fnPtr n C' τs' τ').substLifetimes σ').allLifetimes) ∧
      (∀ x ∈ (BC.Value.fnPtr n C τs τ).allLifetimes ∪ (BC.Value.fnPtr n C' τs' τ').allLifetimes,
        σ' x = σ x) ∧
      (∀ x ∈ Γ_b.lifetimes, σ' x = σ x) ∧
      G.image σ' = G.image σ ∧
      (∃ hb' : LftSubstCompat σ' Γ_b.toLftCtx,
        Γ_bn.toLftCtx = BC.LftCtx.substLifetimesTight σ' Γ_b.toLftCtx (hc := hb')) ∧
      ∃ _ : LftSubstCompat σ'
          (Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C')).toLftCtx,
        (Γn.liftExtend (βs.map σ') (BC.LftVarConstraint.openFree ((βs.map σ').map some)
            (BC.LftVarConstraint.substLifetimes σ' C'))).toLftCtx =
          BC.LftCtx.substLifetimesTight σ'
            (Γ.liftExtend βs (BC.LftVarConstraint.openFree (βs.map some) C')).toLftCtx := by
  let R := (BC.Value.fnPtr n C τs τ).allLifetimes ∪ (BC.Value.fnPtr n C' τs' τ').allLifetimes ∪
    Γ_b.lifetimes ∪ G
  have hCR : ∀ x ∈ BC.LftVarConstraint.lifetimes C', x ∈ R := fun x hx => by
    simp only [R, BC.Value.allLifetimes, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hx))))
  have hfrR : BC.Fresh n βs (Γ.toLftCtx.lifetimes ∪ R) := hfr.mono fun x hx => by
    simp only [R, Finset.mem_union] at hx ⊢
    rcases hx with hx | (((hx | hx) | hx) | hx)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
    · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
    · exact Or.inl (Or.inl (Or.inr hx))
  obtain ⟨γs, hγs⟩ := BC.Fresh.exists ((Γ.toLftCtx.substLifetimes σ).lifetimes ∪ R.image σ) n
  obtain ⟨σ', hmap, hR', -, -, hmerge, hc', heq⟩ := hc.fnPtr_renaming_to γs hCR hfrR hγs
  have hbR : ∀ x ∈ Γ_b.lifetimes, x ∈ R := fun x hx => by simp [R, hx]
  have hGR : ∀ x ∈ G, x ∈ R := fun x hx => by simp [R, hx]
  have hτR : ∀ x ∈ (BC.Value.fnPtr n C τs τ).allLifetimes ∪
      (BC.Value.fnPtr n C' τs' τ').allLifetimes, x ∈ R := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hGimg : G.image σ' = G.image σ := Finset.image_congr fun x hx => hR' x (hGR x hx)
  have hbliveR : ∀ x ∈ Γ_b.live, x ∈ R := fun x hx => hbR x (by simp [BC.LftCtx.lifetimes, hx])
  have hb' : LftSubstCompat σ' Γ_b.toLftCtx := by
    refine ⟨fun γ δ hσ hδ => ?_, fun γ δ hσ => ?_⟩
    · rw [hR' δ (hbliveR δ hδ)] at hσ
      exact hb.live γ δ (hmerge γ δ (hbliveR δ hδ) hσ) hδ
    · by_cases hδ : δ ∈ R
      · rw [hR' δ hδ] at hσ
        exact hb.lftLe γ δ (hmerge γ δ hδ hσ)
      · by_cases hγ : γ ∈ R
        · rw [hR' γ hγ] at hσ
          exact hb.lftLe γ δ (hmerge δ γ hγ hσ.symm).symm
        · exact .deadLe (.mem fun hm => hγ (hbliveR γ hm))
  have hCeq : BC.LftVarConstraint.substLifetimes σ' C' = BC.LftVarConstraint.substLifetimes σ C' := by
    simp only [BC.LftVarConstraint.substLifetimes]
    exact BC.LftVarConstraint.map_rename_congr C' fun x hx => hR' x (hCR x hx)
  refine ⟨σ', ?_, fun x hx => hR' x (hτR x hx), fun x hx => hR' x (hbR x hx), hGimg, ⟨hb', ?_⟩,
    hc', ?_⟩
  · rw [hmap]
    refine hγs.mono fun x hx => ?_
    simp only [Finset.mem_union] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · rw [hΓn, hc.tight_eq] at hx
      exact Finset.mem_union_left _ hx
    · rw [hbn, hb.tight_eq] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (BC.LftCtx.mem_lifetimes_substLifetimes hx)
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (hbR y hy))
    · rw [hGimg] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ (hGR y hy))
    · rw [BC.Value.allLifetimes_substLifetimes] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hyR := hτR y (Finset.mem_union_left _ hy)
      rw [hR' y hyR]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ hyR)
    · rw [BC.Value.allLifetimes_substLifetimes] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hyR := hτR y (Finset.mem_union_right _ hy)
      rw [hR' y hyR]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem σ hyR)
  · rw [hbn, hb.tight_eq, hb'.tight_eq]
    exact (BC.LftCtx.substLifetimes_congr_live fun x hx => hR' x (hbliveR x hx)).symm
  · show Γn.toLftCtx.extend _ _ = _
    rw [hmap, hCeq, hΓn, hc.tight_eq]
    exact heq.symm

end BorrowCheck.LLBCA

end

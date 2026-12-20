module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActDesc470
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FilterKill575
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact107Pre

/-!
# X12-DR: Dead-Right before HID-BELOW-VIEW at the NORM leaf (round m565B)

`reports/bc3-wB-m565.md`; design X12-DR of `reports/bc3-wI-m562.md` (investigator m562I,
kernel-checked in `w4/.../Tests/M562IDRScratch.lean`, `M562IIdxScratch.lean`).

The stale-index classes X12 (exit) / PA5 (pass) — a hidden `γ ≤` the violator's view below a member
of the lowest activated node's LLBCα index — are read ONLY at the NORM leaf, to refute the
HID-BELOW-VIEW outcome of `BC.SubtypeTF.reachedCongr_m413B` (`Env.visNoHbv_core_m457I`). That
trichotomy returns HID-BELOW-VIEW as soon as the view filter is non-empty, without looking at the
index-free dead-image Dead-Right. This file:

* ports m562I's `BC.SubtypeTF.reachedCongrDR_m562I` (Dead-Right first; drop-in), `M562I.image_dead`
  and the index facts of `M562IIdxScratch.lean` that need no downstream import
  (`M562I.X12Ok`, `M562I.x12Ok_iff_filter`, `M562I.x12Ok_filter_kill`,
  `M562I.forgettable_mb_anyIndex`, `M562I.wdrLeaf_anyIndex`);
* **`BC.SubtypeTF.reachedCongrDR4_m565B`** — the four-way split used by the leaves: the region case
  (`β` the hidden `γ`), the INDEX case with a dead image and `M`'s view NOT forgettable (HbvNF),
  Dead-Right, or the normed twin;
* `Env.HbvNFTr_m565B` — the tracked HbvNF outcome (`Env.HidBelowViewTr_m457I`'s index case, with
  the image region dead and `M`'s view not forgettable at the reached index), refuted whenever the
  start index is good (`Env.HbvNFTr_m565B.not_of_good`);
* **`Env.actNormDataLX_m565B`** / **`Env.chainNormDataLX_m565B`** — the activated / fold NORM leaf
  data (`Env.actNormDataL_m473A`, `Env.chainNormDataL_m460A`) WITHOUT the index-goodness premise:
  the old three outcomes, or HbvNF;
* `Env.ActHbvNF_m565B`, `Env.FoldHbvNF_m565B` — the walks' new leftovers (state predicates).

Round m575A (X12-DR step 4, FILTER-KILL; `reports/bc3-wA-m575.md`): the producers run the
filter-tracking descent of `FilterKill575.lean`, so HbvNF's `Hd` lifetime `γ ≤ a` is also below
every source mutable borrow crossed on the path (`BC.Ty.CrossLe_m575A`, a new conjunct of
`Env.HbvNFTr_m565B`); `Env.HbvNFTr_m565B.not_of_cross_m575A` / `.not_of_crossVis_m575A` refute HbvNF
below a borrow whose region is not `Hd`-bad (exit: not hidden), and
`Env.ActHbvNF_m565B.crossHidden_m575A` / `Env.FoldHbvNF_m565B.crossHidden_m575A` state the narrowed
leftovers (L5) / (L6): every mutable borrow crossed between the node and `M` has a HIDDEN view.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ### Ported from investigator m562I -/

/-- **`reachedCongr_m413B` with Dead-Right first** (investigator m562I, `M562IDRScratch.lean`,
    ported): the HBV outcome now also records that the dead-image Dead-Right is unavailable (the
    image region is live, or `M`'s view is not forgettable at the index). -/
theorem BC.SubtypeTF.reachedCongrDR_m562I {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {Α : BC.LftSet} {α : Lifetime} {β : Option Lifetime} {τ_p τ_c P C : BC.Ty}
    {Hd : Lifetime → Prop}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow (some α : Option Lifetime) τ_p τ_c) (.mutBorrow β P C))
    (hwf : (BC.Ty.mutBorrow (some α : Option Lifetime) τ_p τ_c).WellFormed D Δ)
    (hPwf : P.WellFormed D Δ)
    (hlive : ∀ γ ∈ Γ.live, BC.LftLe Γ (some γ) (some α) → Hd γ) :
    ((∃ γ, Hd γ ∧ BC.LftLe Γ (some γ) (some α) ∧
        (β = some γ ∨ ∃ b ∈ Α, BC.LftLe Γ (some γ) b)) ∧
      ¬ (BC.LftDead Γ β ∧
        BC.Forgettable D Δ Γ Α false (.mutBorrow (some α : Option Lifetime) τ_p τ_c))) ∨
    (BC.LftDead Γ β ∧
      BC.Forgettable D Δ Γ Α false (.mutBorrow (some α : Option Lifetime) τ_p τ_c) ∧
      BC.Compat D (.mutBorrow (some α : Option Lifetime) τ_p τ_c) (.mutBorrow β P C)) ∨
    BC.SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) τ_p τ_c) (.mutBorrow β P C) := by
  by_cases hdf : BC.LftDead Γ β ∧
      BC.Forgettable D Δ Γ Α false (.mutBorrow (some α : Option Lifetime) τ_p τ_c)
  · exact .inr (.inl ⟨hdf.1, hdf.2, BC.SubtypeM.toCompat hD h.toSubtype hwf⟩)
  · rcases BC.SubtypeTF.reachedCongr_m413B h hPwf hlive with hb | hd | hn
    · exact .inl ⟨hb, hdf⟩
    · exact .inr (.inl hd)
    · exact .inr (.inr hn)

namespace M562I

/-- **The dead image** (investigator m562I; m553I's `dead_of_good`, restated for the walk's
    `hGF`): the image region `β` of `M` in a stored type GOOD relative to the view, below the
    hidden unprotected view `a`, is dead. -/
theorem image_dead {Γ : BC.LftCtx} {Ω : Env} (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) {a : Lifetime}
    (ha : a ∈ Ω.hidden) (hap : a ∉ Env.prot Γ Ω) {β : Option Lifetime}
    (hle : BC.LftLe (Env.hctx Γ Ω) β (some a))
    (hgood : ∀ l, β = some l → ∀ γ ∈ Ω.hidden,
      BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) → ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) (some l)) :
    BC.LftDead (Env.hctx Γ Ω) β := by
  by_contra hd
  obtain ⟨b, rfl, hbh, -⟩ := Env.lftLe_unprot_m99B hnl hle rfl ha hap hd
  exact hgood b rfl b hbh hle (.reflOld rfl)

/-- The X12 conjunct of the activated shapes (`Env.ExitChainShapeLSAG_m481A` before round m565B),
    as a predicate on an index. -/
def X12Ok (Γ : BC.LftCtx) (Ω : Env) (a : Lifetime) (Α : BC.LftSet) : Prop :=
  ∀ μ ∈ Α, ∀ γ ∈ Ω.hidden,
    BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) → ¬ BC.LftLe (Env.hctx Γ Ω) (some γ) μ

/-- **X12 is exactly a hidden member of the view filter** of the index (m562I). -/
theorem x12Ok_iff_filter {Γ : BC.LftCtx} {Ω : Env} {a : Lifetime} {Α : BC.LftSet} :
    X12Ok Γ Ω a Α ↔ ∀ γ ∈ Ω.hidden, some γ ∉ BC.LftSet.filterLe (Env.hctx Γ Ω) (some a) Α := by
  constructor
  · intro h γ hγ hm
    obtain ⟨-, hle, μ, hμ, hγμ⟩ := BC.LftSet.mem_filterLe.mp hm
    exact h μ hμ γ hγ hle hγμ
  · intro h μ hμ γ hγ hle hγμ
    have hlv : BC.LftLiveOpt (Env.hctx Γ Ω) (some γ) :=
      show γ ∈ (Env.hctx Γ Ω).live from (Env.hctx_live_mem_iff Γ Ω γ).mpr (.inr hγ)
    exact h γ hγ (BC.LftSet.mem_filterLe.mpr ⟨hlv, hle, μ, hμ, hγμ⟩)

/-- **FILTER-KILL** (m562I, the LOCAL index): below a mutable borrow / reservation whose filter
    lifetime `c` is neither hidden nor above an upward hidden constraint target, the filtered index
    satisfies X12's conjunct. -/
theorem x12Ok_filter_kill {Γ : BC.LftCtx} {Ω : Env} (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hup : Env.UpWf Γ Ω)
    {c : Option Lifetime}
    (hc : ∀ y, c = some y → y ∉ Ω.hidden ∧ ∀ cu ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some cu.longer) (some y))
    (a : Lifetime) (Α : BC.LftSet) :
    X12Ok Γ Ω a (BC.LftSet.filterLe (Env.hctx Γ Ω) c Α) := by
  intro μ hμ γ hγ _ hγμ
  obtain ⟨-, hμc, -, -, -⟩ := BC.LftSet.mem_filterLe.mp hμ
  rcases Env.hctx_lftLe_hidden hnl hup (hγμ.trans hμc) γ rfl hγ with
    ⟨z, hz, hzh⟩ | ⟨cu, hcu, z, hz, hcz⟩
  · exact (hc z hz).1 hzh
  · exact (hc z hz).2 cu hcu hcz

/-- **W-DR is index-free (1)** (m562I): LLBCα forgettability of a mutable-borrow VALUE does not
    depend on the index (its premises are the kill-form and the content's forgettability INSIDE,
    where the index is inert, `Forgettable.change_alpha_inside`). -/
theorem forgettable_mb_anyIndex {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : Forgettable D Δ Γ Α inside (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (Α' : BC.LftSet) (inside' : Bool) :
    Forgettable D Δ Γ Α' inside' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  cases h with
  | mutBorrow he hk hf =>
      cases he
      exact .mutBorrow rfl hk hf.change_alpha_inside
  | _ => simp_all

/-- **W-DR is index-free (2)** (m562I): the LLBCα dead wrap `M ↦ DMB(β, P, P, C, C, some M)` at a
    DEAD image region `β` is a legal LLBCα subtyping at EVERY index and loan set, from `M`'s
    forgettability at any one index; its BC view is the image `&β mut (P | C)` itself (the re-check
    is Refl). -/
theorem wdrLeaf_anyIndex {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α₁ : BC.LftSet}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {P C : BC.Ty}
    (hf : Forgettable D Δ Γ Α₁ false (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hd : BC.LftDead Γ β) (hpc : BC.Compat D P C)
    (hct : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow β P C)) :
    (∀ (Α : BC.LftSet) (Λ : Finset LoanId), Subtype D Δ Γ Α Λ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.deadMutBorrow β P P C C (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))) ∧
    (Value.deadMutBorrow β P P C C (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC = .mutBorrow β P C := by
  refine ⟨fun Α Λ => .mutBorrowDeadRight rfl hd (.refl rfl) (forgettable_mb_anyIndex hf Α false) hpc hct, ?_⟩
  simp [Value.toBC]

end M562I

/-! ### The four-way split at a mutable-borrow target (round m565B) -/

/-- **Dead-Right first, four-way** (round m565B; `BC.SubtypeTF.reachedCongr_m413B` refined as in
    m562I's `reachedCongrDR_m562I`, with the two HBV sub-cases separated): a trans-free
    `&α mut (τ_p | τ_c) ≤ &β mut (P | C)` (index `Α`, target well formed) is
    * the REGION case: `β` is a `Hd` lifetime `γ ≤ α` (live, so not dead); or
    * **HbvNF**: `β` dead, a `Hd` lifetime `γ ≤ α` below a member of `Α` (the view filter is not
      empty), the source NOT forgettable at `Α` (so Dead-Right is unavailable), and (round m575A)
      the normed twin does NOT re-check at `Α` (NORM is unavailable too); or
    * Dead-Right (`β` dead, the source forgettable, compatible); or
    * the normed twin `&∅ mut (τ_p | τ_c) ≤ &β mut (P | C)` at `Α`. -/
theorem BC.SubtypeTF.reachedCongrDR4_m565B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {Α : BC.LftSet} {α : Lifetime} {β : Option Lifetime} {τ_p τ_c P C : BC.Ty}
    {Hd : Lifetime → Prop}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow (some α : Option Lifetime) τ_p τ_c) (.mutBorrow β P C))
    (hwfT : (BC.Ty.mutBorrow β P C).WellFormed D Δ)
    (hlive : ∀ γ ∈ Γ.live, BC.LftLe Γ (some γ) (some α) → Hd γ) :
    (∃ γ, Hd γ ∧ BC.LftLe Γ (some γ) (some α) ∧ β = some γ) ∨
    (BC.LftDead Γ β ∧ (∃ γ, Hd γ ∧ BC.LftLiveOpt Γ (some γ) ∧ BC.LftLe Γ (some γ) (some α) ∧
        ∃ b ∈ Α, BC.LftLe Γ (some γ) b) ∧
      ¬ BC.Forgettable D Δ Γ Α false (.mutBorrow (some α : Option Lifetime) τ_p τ_c) ∧
      ¬ BC.SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) τ_p τ_c) (.mutBorrow β P C)) ∨
    (BC.LftDead Γ β ∧
      BC.Forgettable D Δ Γ Α false (.mutBorrow (some α : Option Lifetime) τ_p τ_c) ∧
      BC.Compat D (.mutBorrow (some α : Option Lifetime) τ_p τ_c) (.mutBorrow β P C)) ∨
    BC.SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) τ_p τ_c) (.mutBorrow β P C) := by
  have hPwf : P.WellFormed D Δ := (BC.Ty.WellFormed.mutBorrow_iff.mp hwfT).2.1
  rcases BC.SubtypeTF.mbTarget_le_m413B h with hle | hdr
  · by_cases hβ : BC.LftDead Γ β
    · by_cases hf : BC.Forgettable D Δ Γ Α false (.mutBorrow (some α : Option Lifetime) τ_p τ_c)
      · exact .inr (.inr (.inl ⟨hβ, hf, BC.SubtypeM.toCompat_target hD h.toSubtype hwfT⟩))
      · by_cases hF : BC.LftSet.filterLe Γ (some α) Α = ∅
        · rcases BC.SubtypeTF.normCongr_m410I h hβ hF hPwf with hN | ⟨hf', -⟩
          · exact .inr (.inr (.inr hN))
          · exact absurd hf' hf
        · by_cases hN : BC.SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) τ_p τ_c)
              (.mutBorrow β P C)
          · exact .inr (.inr (.inr hN))
          · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hF
            obtain ⟨hxl, hxα, b, hb, hxb⟩ := BC.LftSet.mem_filterLe.mp hx
            cases x with
            | none => exact absurd hxl id
            | some γ =>
                exact .inr (.inl ⟨hβ, ⟨γ, hlive γ hxl hxα, hxl, hxα, b, hb, hxb⟩, hf, hN⟩)
    · cases β with
      | none => exact absurd (.emptyDead rfl) hβ
      | some b =>
          have hb : b ∈ Γ.live := by
            by_contra hn
            exact hβ (.dead rfl hn)
          exact .inl ⟨b, hlive b hb hle, hle, rfl⟩
  · exact .inr (.inr (.inl hdr))

/-! ### HbvNF: the tracked outcome -/

/-- Proof-only (round m565B): **HbvNF on the TRACKED reached outcome** — `Env.HidBelowViewTr_m457I`'s
    INDEX case with the image region DEAD and `M`'s view `u` NOT forgettable at the reached index
    `Α'` (so the index-free dead-image Dead-Right is unavailable): the tracked image node
    `&β mut (τ'_p | τ'_c)` of `τ` along `P`, the bounded index, the rebuild, a `Hd` lifetime
    `γ ≤ a` below a member of `Α'`. Round m575A: `γ` is also below every source mutable borrow
    crossed on `P` (`BC.Ty.CrossLe_m575A`, from the filter-tracking descent), and the NORMED view
    does not re-check against the image at `Α'` (NORM-FAIL: the producers retry NORM before
    returning HbvNF). Round m584A (HIDE-NORM's retarget, corrections C2 / C4 of
    `reports/bc3-wC-m580.md`): EVERY live `γ ≤ a` below a member of `Α'` is below a member of the
    START index `Α` and below every crossed source mutable borrow (`BC.Ty.CrossLe_m575A`) — the
    producers derive it from the filter tracking, the bound `ArlBound`, `hlive` and `hGF`, so a
    consumer needs neither premise. -/
def Env.HbvNFTr_m565B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γh : BC.LftCtx)
    (Hd : Lifetime → Prop) (Α : BC.LftSet) (σ τ : BC.Ty) (P : BC.PathElems) (u : BC.Ty)
    (a : Lifetime) : Prop :=
  ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty) (Α' : BC.LftSet),
    BC.SubtypeTF D Δ Γh Α' u (.mutBorrow β τ'_p τ'_c) ∧
    BC.SubtypeTF.DescTgt_m186B D Δ τ (.mutBorrow β τ'_p τ'_c) ∧
    BC.Ty.TgtAlong_m457I D τ P (.mutBorrow β τ'_p τ'_c) ∧ BC.LftSet.ArlBound Γh Α τ Α' ∧
    (∀ w σ', BC.Ty.LoanReplaceFP σ P u w σ' →
      BC.SubtypeTF D Δ Γh Α' w (.mutBorrow β τ'_p τ'_c) → BC.SubtypeTF D Δ Γh Α σ' τ) ∧
    BC.LftDead Γh β ∧
    (∃ γ, Hd γ ∧ BC.LftLe Γh (some γ) (some a) ∧ (∃ b ∈ Α', BC.LftLe Γh (some γ) b) ∧
      BC.Ty.CrossLe_m575A Γh γ σ P) ∧
    ¬ BC.Forgettable D Δ Γh Α' false u ∧
    (∀ (τ_p τ_c : BC.Ty), u = .mutBorrow (some a : Option Lifetime) τ_p τ_c →
      ¬ BC.SubtypeTF D Δ Γh Α' (.mutBorrow (none : Option Lifetime) τ_p τ_c)
        (.mutBorrow β τ'_p τ'_c)) ∧
    ∀ γ ∈ Γh.live, BC.LftLe Γh (some γ) (some a) → ∀ b ∈ Α', BC.LftLe Γh (some γ) b →
      (∃ μ ∈ Α, BC.LftLe Γh (some γ) μ) ∧ BC.Ty.CrossLe_m575A Γh γ σ P

/-- HbvNF is a tracked HID-BELOW-VIEW. -/
theorem Env.HbvNFTr_m565B.toHbvTr {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {u : BC.Ty}
    {a : Lifetime} (h : Env.HbvNFTr_m565B D Δ Γh Hd Α σ τ P u a) :
    Env.HidBelowViewTr_m457I D Δ Γh Hd Α σ τ P u a := by
  obtain ⟨β, p, c, Β, hs, ht, hT, hB, hr, -, ⟨γ, hγ, hγa, ⟨b, hb, hγb⟩, -⟩, -, -⟩ := h
  exact ⟨β, p, c, Β, hs, ht, hT, hB, hr, γ, hγ, hγa, .inr ⟨b, hb, hγb⟩⟩

/-- **HbvNF is refuted at a good start index** (VIS-NO-HBV's core): with no `Hd` lifetime `γ ≤ a`
    below a member of the start index, a lifetime of `τ`, or `∅`. -/
theorem Env.HbvNFTr_m565B.not_of_good {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {u : BC.Ty}
    {a : Lifetime}
    (hA : ∀ μ ∈ Α, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) → ¬ BC.LftLe Γh (some γ) μ)
    (hτ : ∀ l ∈ τ.lifetimes, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) →
      ¬ BC.LftLe Γh (some γ) (some l))
    (hnone : ∀ γ, Hd γ → ¬ BC.LftLe Γh (some γ) none) :
    ¬ Env.HbvNFTr_m565B D Δ Γh Hd Α σ τ P u a :=
  fun h => Env.visNoHbv_core_m457I hA hτ hnone h.toHbvTr

/-- **HbvNF names a stale start index**: when no `Hd` lifetime `γ ≤ a` is below a lifetime of `τ`
    or below `∅`, the `Hd` lifetime of HbvNF is below a member of the START index `Α` (the
    descent's `ArlBound`). -/
theorem Env.HbvNFTr_m565B.stale {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {u : BC.Ty}
    {a : Lifetime} (h : Env.HbvNFTr_m565B D Δ Γh Hd Α σ τ P u a)
    (hτ : ∀ l ∈ τ.lifetimes, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) →
      ¬ BC.LftLe Γh (some γ) (some l))
    (hnone : ∀ γ, Hd γ → ¬ BC.LftLe Γh (some γ) none) :
    ∃ μ ∈ Α, ∃ γ, Hd γ ∧ BC.LftLe Γh (some γ) (some a) ∧ BC.LftLe Γh (some γ) μ := by
  by_contra hn
  exact Env.HbvNFTr_m565B.not_of_good
    (fun μ hμ γ hγ hγa hγμ => hn ⟨μ, hμ, γ, hγ, hγa, hγμ⟩) hτ hnone h

/-! ### FILTER-KILL (round m575A, X12-DR step 4) -/

/-- **HbvNF below a borrow whose region is not `Hd`-bad is impossible** (round m575A, FILTER-KILL on
    the tracked descent): the `Hd` lifetime `γ ≤ a` of HbvNF is below every source mutable borrow
    `&c mut …` crossed on the path (`BC.Ty.CrossLe_m575A`, recorded by the producers from the
    filter tracking `BC.Ty.SrcFilt_m575A` and `hGF`), so a crossed borrow with no `Hd` lifetime
    `γ ≤ a` below its region refutes it. -/
theorem Env.HbvNFTr_m565B.not_of_cross_m575A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} {Α : BC.LftSet} {σ τ : BC.Ty} {P : BC.PathElems} {u : BC.Ty}
    {a : Lifetime} (h : Env.HbvNFTr_m565B D Δ Γh Hd Α σ τ P u a) {P₁ P₂ : BC.PathElems}
    {c : Option Lifetime} {τ_p τ_c : BC.Ty} (hP : P = P₁ ++ .deref :: P₂)
    (hn : BC.Ty.LoanAtFP σ P₁ (.mutBorrow (BC.LftVar.ofOpt c) τ_p τ_c))
    (hc : ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) → ¬ BC.LftLe Γh (some γ) c) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨γ, hγ, hγa, -, hcr⟩, -, -⟩ := h
  exact hc γ hγ hγa (hcr P₁ P₂ c τ_p τ_c hP hn)

/-- **FILTER-KILL, exit form** (`Hd` = the hidden lifetimes): HbvNF is impossible below a crossed
    source mutable borrow whose region is not hidden (dead, `∅`, or a non-hidden live lifetime) —
    above a hidden lifetime `Γ^Ω` orders only hidden ones (`Env.hctx_lftLe_hidden`). -/
theorem Env.HbvNFTr_m565B.not_of_crossVis_m575A {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω)
    {Α : BC.LftSet} {σ τ : BC.Ty}
    {P : BC.PathElems} {u : BC.Ty} {a : Lifetime}
    (h : Env.HbvNFTr_m565B D Δ (Env.hctx Γ Ω) (· ∈ Ω.hidden) Α σ τ P u a)
    {P₁ P₂ : BC.PathElems} {c : Option Lifetime} {τ_p τ_c : BC.Ty} (hP : P = P₁ ++ .deref :: P₂)
    (hn : BC.Ty.LoanAtFP σ P₁ (.mutBorrow (BC.LftVar.ofOpt c) τ_p τ_c))
    (hc : ∀ y, c = some y → y ∉ Ω.hidden ∧ ∀ cu ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some cu.longer) (some y)) :
    False := by
  refine h.not_of_cross_m575A hP hn fun γ hγ _ hγc => ?_
  rcases Env.hctx_lftLe_hidden hnl hup hγc γ rfl hγ with
    ⟨y, rfl, hy⟩ | ⟨cu, hcu, y, rfl, hcy⟩
  · exact (hc y rfl).1 hy
  · exact (hc y rfl).2 cu hcu hcy

/-- **A live `γ ≤ a` below a member of a descent index bounded by `Α` (or by `τ`'s lifetimes) is
    below a member of `Α`** (round m584A): the `τ` alternative is refuted by `hGF` (through
    `hlive`), `∅` by the liveness of `γ`. -/
theorem BC.LftSet.ArlBound.below_m584A {Γ : BC.LftCtx} {Α Α' : BC.LftSet} {τ : BC.Ty}
    (hB : BC.LftSet.ArlBound Γ Α τ Α') {Hd : Lifetime → Prop} {a : Lifetime}
    (hlive : ∀ γ ∈ Γ.live, BC.LftLe Γ (some γ) (some a) → Hd γ)
    (hGF : ∀ l ∈ τ.lifetimes, ∀ γ, Hd γ → BC.LftLe Γ (some γ) (some a) →
      ¬ BC.LftLe Γ (some γ) (some l))
    {γ : Lifetime} (hγl : γ ∈ Γ.live) (hγa : BC.LftLe Γ (some γ) (some a)) {b : Option Lifetime}
    (hb : b ∈ Α') (hγb : BC.LftLe Γ (some γ) b) : ∃ μ ∈ Α, BC.LftLe Γ (some γ) μ := by
  obtain ⟨δ, hbδ, hδ⟩ := hB b hb
  have hγδ := BC.LftLe.trans hγb hbδ
  rcases hδ with hδ | hδ
  · exact ⟨δ, hδ, hγδ⟩
  · cases δ with
    | none => exact (BC.LftLiveOpt.not_le_none (show BC.LftLiveOpt Γ (some γ) from hγl) hγδ).elim
    | some z => exact (hGF z (hδ z rfl) γ (hlive γ hγl hγa) hγa hγδ).elim

/-! ### The NORM leaves without the index premise -/

/-- **The activated leaf's BC data without the index premise** (round m565B; `Env.actNormDataL_m473A`
    with `hGI` dropped): the three outcomes of `Env.actNormDataL_m473A`, or HbvNF (the tracked
    HID-BELOW-VIEW index case at a dead image with `M`'s view not forgettable). The region case of
    HID-BELOW-VIEW is still refuted by `hGF`; Dead-Right is tried BEFORE the index case
    (`BC.SubtypeTF.reachedCongrDR4_m565B`). -/
theorem Env.actNormDataLX_m565B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} (hD : D.WellFormed) {Α : BC.LftSet} {ad : Bool} {u c : Value}
    {τ_s : BC.Ty} (hwfu : u.WellFormed D Δ Γh Α ad) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) {Q : PathElems} {Q' : BC.PathElems} (hsQ : c.SLPathFP Q Q')
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrM : Read c Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hlive : ∀ γ ∈ Γh.live, BC.LftLe Γh (some γ) (some a) → Hd γ)
    (hGF : ∀ l ∈ τ_s.lifetimes, ∀ γ, Hd γ → BC.LftLe Γh (some γ) (some a) →
      ¬ BC.LftLe Γh (some γ) (some l)) :
    (∃ c', Write c Q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) c' ∧
      BC.Subtype D Δ.toBC Γh Α c'.toBC τ_s) ∨
    (∃ (P₁ P₂ : BC.PathElems) (u₁ t : BC.Ty) (Α' : BC.LftSet), Q' = P₁ ++ P₂ ∧
      BC.Ty.LoanAtFP c.toBC P₁ u₁ ∧ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' u₁ t ∧
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC τ_s t ∧ BC.Ty.TgtAlong_m457I D τ_s P₁ t ∧
      ∀ w' σ', BC.Ty.LoanReplaceFP c.toBC P₁ u₁ w' σ' → BC.SubtypeTF D Δ.toBC Γh Α' w' t →
        BC.SubtypeTF D Δ.toBC Γh Α σ' τ_s) ∨
    (∃ (t : BC.Ty) (Α' : BC.LftSet),
      ((∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
          t = .mutLoan (BC.LftVar.ofOpt ρ) τ' ∧ BC.Ty.TgtAlong_m457I D τ_s Q' t) ∨
        (BC.SubtypeTF.DescTgt_m186B D Δ.toBC τ_s t ∧
          ((∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow β τ'_p τ'_c) ∨
            ∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ'))) ∧
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC t ∧
      ∀ w' σ', BC.Ty.LoanReplaceFP c.toBC Q' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC
          w' σ' → BC.SubtypeTF D Δ.toBC Γh Α' w' t →
        BC.SubtypeTF D Δ.toBC Γh Α σ' τ_s) ∨
    Env.HbvNFTr_m565B D Δ.toBC Γh Hd Α c.toBC τ_s Q'
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a := by
  have hres := Value.actDescTrF_m575A hD hwfu hs hc hsQ hrM
  have hfty : τ_s.WellFormed D Δ.toBC := Value.actStored_tyWf_m473A hs hwfu
  have hto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
      .mutBorrow (none : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  rcases hres with ⟨t, Β, hsub, ht, hTt, hB, -, hF, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hTt, hB, -, hr⟩
  · rw [hto] at hsub hr ⊢
    rcases BC.SubtypeTF.reachedMBTrRF_m575A _ (Nat.lt_succ_self t.size) hsub ht hTt hB hF hr with
      ⟨A, Β', hjb, hrbb⟩ | ⟨ρ, τ', Β', hρ, hkill, hfg, hTr, hrbr⟩ |
        ⟨t', Β', hdt, hrb', ⟨β, τ', rfl, hd⟩, hf, hcm⟩ |
        ⟨β, P, C, Β', hjc, htg', hT', hB', hF', hrb'⟩
    · exact .inr (.inr (.inl ⟨.bot A, Β', .inl ⟨A, rfl⟩, .inl ⟨A, rfl, hjb⟩, hrbb⟩))
    · exact .inr (.inr (.inl ⟨.mutLoan (BC.LftVar.ofOpt ρ) τ', Β', .inr (.inl ⟨ρ, τ', rfl, hTr⟩),
        .inr (.inl ⟨ρ, τ', rfl, hρ, hkill, hfg⟩), hrbr⟩))
    · exact .inr (.inr (.inl ⟨_, Β', .inr (.inr ⟨hdt, .inr ⟨β, τ', rfl⟩⟩),
        .inr (.inr ⟨.inr ⟨β, τ', rfl, hd⟩, hf, hcm⟩), hrb'⟩))
    · rcases BC.SubtypeTF.reachedCongrDR4_m565B hD hjc (htg'.1 hD hfty) hlive with
        ⟨γ, hγ, hγa, rfl⟩ | ⟨hβ, hidx, hnf, hnN⟩ | ⟨hβ, hf, hcomp⟩ | hN
      · have hmem : γ ∈ (BC.Ty.mutBorrow (some γ : Option Lifetime) P C).lifetimes := by
          simp [BC.Ty.lifetimes]
        exact (hGF γ (hT'.lifetimes_subset hmem) γ hγ hγa .refl).elim
      · obtain ⟨γ, hγ, hγl, hγa, b, hb, hγb⟩ := hidx
        exact .inr (.inr (.inr ⟨β, P, C, Β', hjc, htg', hT', hB', hrb', hβ,
          ⟨γ, hγ, hγa, ⟨b, hb, hγb⟩, hF'.crossLe hγl hb hγb fun l hl => hGF l hl γ hγ hγa⟩, hnf,
          fun p q hu => by
            simp only [BC.Ty.mutBorrow.injEq] at hu
            obtain ⟨-, rfl, rfl⟩ := hu
            exact hnN,
          fun g hgl hga b' hb' hgb' => ⟨BC.LftSet.ArlBound.below_m584A hB' hlive hGF hgl hga hb' hgb',
            hF'.crossLe hgl hb' hgb' fun l hl => hGF l hl g (hlive g hgl hga) hga⟩⟩))
      · exact .inr (.inr (.inl ⟨_, Β', .inr (.inr ⟨htg', .inl ⟨β, P, C, rfl⟩⟩),
          .inr (.inr ⟨.inl ⟨β, P, C, rfl, hβ⟩, hf, hcomp⟩), hrb'⟩))
      · obtain ⟨c', hW⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
        have hrep := hsQ.write_toBC hrM hW
        rw [hto, hton] at hrep
        exact .inl ⟨c', hW, (hrb' _ _ hrep hN).toSubtype⟩
  · exact .inr (.inl ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hTt, hr⟩)

/-- **The fold leaf's BC data without the index premise** (round m565B; `Env.chainNormDataL_m460A`
    with `hGI` dropped): its three outcomes, or HbvNF at the field type. -/
theorem Env.chainNormDataLX_m565B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} (hD : D.WellFormed) {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hwfK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ Γh Α ad)
    {k : Nat} (hk : k < vs.length) {Q : PathElems} {Q' : BC.PathElems}
    (hsQ : vs[k].SLPathFP Q Q') {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hlive : ∀ γ ∈ Γh.live, BC.LftLe Γh (some γ) (some a) → Hd γ)
    (hGF : ∀ l ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes, ∀ γ, Hd γ →
      BC.LftLe Γh (some γ) (some a) → ¬ BC.LftLe Γh (some γ) (some l)) :
    (∃ c', Write vs[k] Q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) c' ∧
      BC.Subtype D Δ.toBC Γh Α c'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
    (∃ (P₁ P₂ : BC.PathElems) (u₁ t : BC.Ty) (Α' : BC.LftSet), Q' = P₁ ++ P₂ ∧
      BC.Ty.LoanAtFP vs[k].toBC P₁ u₁ ∧ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' u₁ t ∧
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t ∧
      BC.Ty.TgtAlong_m457I D (T_d.fieldTypesExists n αs τs (ηs.map some))[k] P₁ t ∧
      BC.LftSet.ArlBound Γh Α (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Α' ∧
      ∀ w' σ', BC.Ty.LoanReplaceFP vs[k].toBC P₁ u₁ w' σ' → BC.SubtypeTF D Δ.toBC Γh Α' w' t →
        BC.SubtypeTF D Δ.toBC Γh Α σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
    (∃ (t : BC.Ty) (Α' : BC.LftSet),
      ((∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
          t = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨
        BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t) ∧
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC t ∧
      ∀ w' σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC
          w' σ' → BC.SubtypeTF D Δ.toBC Γh Α' w' t →
        BC.SubtypeTF D Δ.toBC Γh Α σ' (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
    Env.HbvNFTr_m565B D Δ.toBC Γh Hd Α vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
      Q' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a := by
  obtain ⟨T_d₁, hT₁, hk₁, hres⟩ := Value.fieldDescTrF_of_wf_m575A hD hwfK hk hsQ hrM
  cases hT.unique hT₁
  obtain ⟨T_d₂, hT₂, -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK
  cases hT.unique hT₂
  have hfty : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
      .mutBorrow (none : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  rcases hres with ⟨t, Β, hs, ht, hTt, hB, -, hF, hr⟩ |
    ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hTt, hB, -, hr⟩
  · rw [hto] at hs hr ⊢
    rcases BC.SubtypeTF.reachedMBTrRF_m575A _ (Nat.lt_succ_self t.size) hs ht hTt hB hF hr with
      ⟨A, Β', hjb, hrbb⟩ | ⟨ρ, τ', Β', hρ, hkill, hfg, -, hrbr⟩ |
        ⟨t', Β', hdt, hrb', ⟨β, τ', rfl, hd⟩, hf, hc⟩ |
        ⟨β, P, C, Β', hjc, htg', hT', hB', hF', hrb'⟩
    · exact .inr (.inr (.inl ⟨.bot A, Β', .inl ⟨A, rfl⟩, .inl ⟨A, rfl, hjb⟩, hrbb⟩))
    · exact .inr (.inr (.inl ⟨.mutLoan (BC.LftVar.ofOpt ρ) τ', Β', .inr (.inl ⟨ρ, τ', rfl⟩),
        .inr (.inl ⟨ρ, τ', rfl, hρ, hkill, hfg⟩), hrbr⟩))
    · exact .inr (.inr (.inl ⟨_, Β', .inr (.inr hdt), .inr (.inr ⟨.inr ⟨β, τ', rfl, hd⟩, hf, hc⟩),
        hrb'⟩))
    · rcases BC.SubtypeTF.reachedCongrDR4_m565B hD hjc (htg'.1 hD hfty) hlive with
        ⟨γ, hγ, hγa, rfl⟩ | ⟨hβ, hidx, hnf, hnN⟩ | ⟨hβ, hf, hcomp⟩ | hN
      · have hmem : γ ∈ (BC.Ty.mutBorrow (some γ : Option Lifetime) P C).lifetimes := by
          simp [BC.Ty.lifetimes]
        exact (hGF γ (hT'.lifetimes_subset hmem) γ hγ hγa .refl).elim
      · obtain ⟨γ, hγ, hγl, hγa, b, hb, hγb⟩ := hidx
        exact .inr (.inr (.inr ⟨β, P, C, Β', hjc, htg', hT', hB', hrb', hβ,
          ⟨γ, hγ, hγa, ⟨b, hb, hγb⟩, hF'.crossLe hγl hb hγb fun l hl => hGF l hl γ hγ hγa⟩, hnf,
          fun p q hu => by
            simp only [BC.Ty.mutBorrow.injEq] at hu
            obtain ⟨-, rfl, rfl⟩ := hu
            exact hnN,
          fun g hgl hga b' hb' hgb' => ⟨BC.LftSet.ArlBound.below_m584A hB' hlive hGF hgl hga hb' hgb',
            hF'.crossLe hgl hb' hgb' fun l hl => hGF l hl g (hlive g hgl hga) hga⟩⟩))
      · exact .inr (.inr (.inl ⟨_, Β', .inr (.inr htg'), .inr (.inr ⟨.inl ⟨β, P, C, rfl, hβ⟩, hf,
          hcomp⟩), hrb'⟩))
      · obtain ⟨c', hW⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
        have hrep := hsQ.write_toBC hrM hW
        rw [hto, hton] at hrep
        exact .inl ⟨c', hW, (hrb' _ _ hrep hN).toSubtype⟩
  · exact .inr (.inl ⟨P₁, P₂, u₁, t, Β, hP, hst, hj, ht, hTt, hB, hr⟩)

/-! ### The walks' new leftovers -/

/-- Proof-only (round m565B): **HbvNF at an activated node's NORM leaf** (the activated chain
    walk's new leftover, exit `Hd = (· ∈ Ω.hidden)`, pass `Hd = (· ∈ (Env.hctx Γ Ω).live)`): `M`
    (view `a`) at the `SLPathFP` path `S` of the content `c` of the activated node `u` read at the
    pin path `Q` (stored type `τ_s`); the node's LLBCα index is STALE (a `Hd` lifetime `γ ≤ a`
    below a member of it), and the tracked descent of the stored typing reaches `M` at a dead
    image with the HbvNF outcome (`M`'s view not forgettable: no Dead-Right). -/
def Env.ActHbvNF_m565B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Hd : Lifetime → Prop)
    (Ω : Env) (root : Value) (π : Path) : Prop :=
  ∃ (Q S : PathElems) (S' : BC.PathElems) (u c : Value) (τ_s : BC.Ty) (ℓ : LoanId)
    (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    π.projs = Q ++ .loan :: S ∧ Read root Q u ∧ root.PinAlong Q ∧ u.actStored = some τ_s ∧
    u.childAt .loan = some c ∧ c.SLPathFP S S' ∧
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
    (∃ μ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q, ∃ γ, Hd γ ∧
      BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) ∧ BC.LftLe (Env.hctx Γ Ω) (some γ) μ) ∧
    Env.HbvNFTr_m565B D Δ.toBC (Env.hctx Γ Ω) Hd (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC
      τ_s S' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a

/-- Proof-only (round m565B): **HbvNF at a fold's NORM leaf** (the fold-level chain walk's new
    leftover): `M` (view `a`) at the `SLPathFP` path `Q` of the field `k` (value `f`) of the
    unanchored fold read at the pin path `Q₁`; the fold's LLBCα index is STALE and the tracked
    field descent reaches `M` at a dead image with the HbvNF outcome. -/
def Env.FoldHbvNF_m565B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Hd : Lifetime → Prop)
    (Ω : Env) (root : Value) (π : Path) : Prop :=
  ∃ (Q₁ Q : PathElems) (Q' : BC.PathElems) (k : Nat) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (f : Value) (T_d : BC.TypeDecl) (ℓ : LoanId) (α₀ a : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    π.projs = Q₁ ++ .field k :: Q ∧ Read root Q₁ (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧
    root.PinAlong Q₁ ∧ vs[k]? = some f ∧ f.SLPathFP Q Q' ∧ D.HasTypeDecl T T_d ∧
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
    (∃ μ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₁, ∃ γ, Hd γ ∧
      BC.LftLe (Env.hctx Γ Ω) (some γ) (some a) ∧ BC.LftLe (Env.hctx Γ Ω) (some γ) μ) ∧
    ∃ F, (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧
      Env.HbvNFTr_m565B D Δ.toBC (Env.hctx Γ Ω) Hd (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₁) f.toBC
        F Q' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a

/-! ### FILTER-KILL at the leftovers (round m575A) -/

/-- **A crossed value-level borrow refutes HbvNF unless its view is `Hd`-bad** (round m575A): `M`
    at the `SLPathFP` path `S` of `c`, an `MB` with view `α'` read at the value prefix `S₁`
    (`S = S₁ ++ deref :: S₂`): some `Hd` lifetime `γ ≤ a` is below `α'`. -/
theorem Env.HbvNFTr_m565B.crossV_m575A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γh : BC.LftCtx}
    {Hd : Lifetime → Prop} {Α : BC.LftSet} {c : Value} {τ : BC.Ty} {S : PathElems}
    {S' : BC.PathElems} {u : BC.Ty} {a : Lifetime} (h : Env.HbvNFTr_m565B D Δ Γh Hd Α c.toBC τ S' u a)
    (hsS : c.SLPathFP S S') {S₁ S₂ : PathElems} (hS : S = S₁ ++ .deref :: S₂) {ℓ' : LoanId}
    {α₀' : Lifetime} {α' : Option Lifetime} {τ₀ τ' : BC.Ty} {w' : Value}
    (hr : Read c S₁ (.mutBorrow ℓ' α₀' α' τ₀ τ' w')) :
    ∃ γ, Hd γ ∧ BC.LftLe Γh (some γ) (some a) ∧ BC.LftLe Γh (some γ) α' := by
  obtain ⟨S₁', S₂', hS', hn⟩ := hsS.mbCross_m575A hS hr
  by_contra hno
  exact h.not_of_cross_m575A hS' hn fun γ hγ hγa hγc => hno ⟨γ, hγ, hγa, hγc⟩

/-- **FILTER-KILL at the activated leftover (L5), exit form** (round m575A): every mutable borrow
    crossed in the activated node's content between the node and `M` has a HIDDEN view region
    (above which, in `Γ^Ω`, a hidden `γ ≤ a` sits); a non-hidden-view borrow there (dead, `∅`, or a
    non-hidden live region) refutes (L5). -/
theorem Env.ActHbvNF_m565B.crossHidden_m575A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {root : Value} {π : Path} (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω)
    (h : Env.ActHbvNF_m565B D Δ Γ (· ∈ Ω.hidden) Ω root π) :
    ∃ (Q S : PathElems) (u c : Value) (τ_s : BC.Ty), π.projs = Q ++ .loan :: S ∧
      Read root Q u ∧ root.PinAlong Q ∧ u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
      ∀ (S₁ S₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
        (τ₀ τ' : BC.Ty) (w' : Value), S = S₁ ++ .deref :: S₂ →
        Read c S₁ (.mutBorrow ℓ' α₀' α' τ₀ τ' w') →
        ∃ y, α' = some y ∧ (y ∈ Ω.hidden ∨ ∃ cu ∈ Ω.upConstraints, BC.LftLe Γ (some cu.longer) (some y)) := by
  obtain ⟨Q, S, S', u, c, τ_s, _, _, _, _, _, _, hπ, hrQ, hpQ, hs, hc, hsS, -, -, hnf⟩ := h
  refine ⟨Q, S, u, c, τ_s, hπ, hrQ, hpQ, hs, hc, fun S₁ S₂ ℓ' α₀' α' τ₀ τ' w' hS hr => ?_⟩
  obtain ⟨γ, hγ, -, hγc⟩ := hnf.crossV_m575A hsS hS hr
  rcases Env.hctx_lftLe_hidden hnl hup hγc γ rfl hγ with ⟨y, rfl, hy⟩ | ⟨cu, hcu, y, rfl, hcy⟩
  · exact ⟨y, rfl, .inl hy⟩
  · exact ⟨y, rfl, .inr ⟨cu, hcu, hcy⟩⟩

/-- **FILTER-KILL at the fold leftover (L6), exit form** (round m575A). -/
theorem Env.FoldHbvNF_m565B.crossHidden_m575A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {root : Value} {π : Path} (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω)
    (h : Env.FoldHbvNF_m565B D Δ Γ (· ∈ Ω.hidden) Ω root π) :
    ∃ (Q₁ Q : PathElems) (k : Nat) (f : Value), π.projs = Q₁ ++ .field k :: Q ∧
      root.PinAlong Q₁ ∧
      (∃ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty)
        (vs : List Value) (ηs : List Lifetime) (φ : Bool),
        Read root Q₁ (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧ vs[k]? = some f) ∧
      ∀ (S₁ S₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
        (τ₀ τ' : BC.Ty) (w' : Value), Q = S₁ ++ .deref :: S₂ →
        Read f S₁ (.mutBorrow ℓ' α₀' α' τ₀ τ' w') →
        ∃ y, α' = some y ∧ (y ∈ Ω.hidden ∨ ∃ cu ∈ Ω.upConstraints, BC.LftLe Γ (some cu.longer) (some y)) := by
  obtain ⟨Q₁, Q, Q', k, T, n, αs, θ, τs, vs, ηs, φ, f, _, _, _, _, _, _, _, hπ, hrK, hpQ, hf,
    hsQ, -, -, -, F, -, hnf⟩ := h
  refine ⟨Q₁, Q, k, f, hπ, hpQ, ⟨T, n, αs, θ, τs, vs, ηs, φ, hrK, hf⟩,
    fun S₁ S₂ ℓ' α₀' α' τ₀ τ' w' hS hr => ?_⟩
  obtain ⟨γ, hγ, -, hγc⟩ := hnf.crossV_m575A hsQ hS hr
  rcases Env.hctx_lftLe_hidden hnl hup hγc γ rfl hγ with ⟨y, rfl, hy⟩ | ⟨cu, hcu, y, rfl, hcy⟩
  · exact ⟨y, rfl, .inl hy⟩
  · exact ⟨y, rfl, .inr ⟨cu, hcu, hcy⟩⟩

end BorrowCheck.LLBCA

end

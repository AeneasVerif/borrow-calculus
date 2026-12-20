module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.HiddenCollapse
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.G19Entry384

/-!
# BC endability out of the hidden extension (round m463B; port of investigator m462I's scratch)

`reports/bc3-wI-m462.md` item 2, `reports/bc3-wB-m463.md`: `BC.EndableUnhctx_m459I` — BC
    endability of a hidden-free type in `Γ^Ω` gives it in `Γ` — PROVED from `hidden_wf`'s first two
    conjuncts (the hidden list duplicate-free, no hidden lifetime live in `Γ`), through the tree's
    anchor-root collapse (`Env.hctx_collapse_lftMorph`, `BC.SubtypeM.collapse`,
    `BC.Forgettable.collapse`) and the layout-equivalence round trip (as `BC.Subtype.hctx_reflect_extend`
    does for `Γ ∪ {γ⃗, ∅}`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck HiddenCollapse
open BorrowCheck.BC (LftMorph)

variable {D : BC.DeclCtx}

/-- Proof-only (m459I's owed statement, `M459IShadowScratch.lean`): **BC endability of a hidden-free
    well-formed type in `Γk^Ω` gives it in `Γk`**. -/
def BC.EndableUnhctx_m459I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γk : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ τ : BC.Ty, (∀ y ∈ Ω.hidden, y ∉ τ.lifetimes) → τ.WellFormed D Δ.toBC →
    τ.Endable D Δ.toBC (Env.hctx Γk Ω) → τ.Endable D Δ.toBC Γk

/-- The anchor-root collapse is a morphism `Γ^Ω → Γ` (no extension), using the upward-constraint
    reachability condition (`Env.UpWf.2.2`). -/
theorem Env.hctx_morph_m462I {Γ : BC.LftCtx} {Ω : Env} (hnd : Ω.hidden.Nodup)
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hup : ∀ β ∈ Γ.live, ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.reach {β} →
      BC.LftLe Γ (some β) (some c.longer)) :
    LftMorph (Option.map (Env.anchorRoot Γ Ω (Env.freshOut Γ))) (Env.hctx Γ Ω) Γ ∧
      ∀ x, x ∉ Ω.hidden → Env.anchorRoot Γ Ω (Env.freshOut Γ) x = x := by
  have hfix : ∀ x, x ∉ Ω.hidden → Env.anchorRoot Γ Ω (Env.freshOut Γ) x = x := fun x hx =>
    root_of_fixed (Env.anchorParent_fix hx)
  have hedge : ∀ c ∈ Env.hctxAnchors Γ Ω,
      Env.anchorRoot Γ Ω (Env.freshOut Γ) c.shorter =
        Env.anchorRoot Γ Ω (Env.freshOut Γ) c.longer := fun c hc => by
    change root _ _ _ = root _ _ _
    rw [← Env.anchorParent_edge hnd hc, root_edge]
  refine ⟨Env.hctx_collapse_lftMorph _ hX (fun _ hk => hk) (fun _ hxΓ _ => hxΓ) hfix hedge ?_,
    hfix⟩
  intro c hc
  obtain ⟨hcu, hcs, _, hclnh⟩ := Env.mem_hctxUp.mp hc
  rw [hfix c.longer hclnh]
  by_cases hrl : Env.anchorRoot Γ Ω (Env.freshOut Γ) c.shorter ∈ Γ.live
  · exact hup _ hrl c hcu (Env.anchorRoot_mem_reach hX hcs hrl)
  · exact .deadLe (.dead rfl hrl)

/-- A hidden-free well-formed type is fixed by the collapse up to layout equivalence: it is a
    subtype of its image and conversely, in any context. -/
theorem BC.Ty.collapse_roundtrip_m462I {Δ : BC.TyVarCtx} {Γ Θ : BC.LftCtx} {Ω : Env}
    (hD : D.WellFormed)
    (hfix : ∀ x, x ∉ Ω.hidden → Env.anchorRoot Γ Ω (Env.freshOut Γ) x = x)
    {τ : BC.Ty} (hfree : ∀ y ∈ Ω.hidden, y ∉ τ.lifetimes) (hw : τ.WellFormed D Δ) :
    BC.Subtype D Δ Θ ∅ (τ.substLifetimes (Env.anchorRoot Γ Ω (Env.freshOut Γ))) τ ∧
      BC.Subtype D Δ Θ ∅ τ (τ.substLifetimes (Env.anchorRoot Γ Ω (Env.freshOut Γ))) := by
  have hfix₀ : ∀ a ∈ τ.lifetimes, Env.anchorRoot Γ Ω (Env.freshOut Γ) a = id a := fun a ha =>
    hfix a fun hH => hfree a hH ha
  have hL := BC.Ty.layoutEquivalent_substLifetimes_agree hD (τ.size + 1) τ
    (Nat.lt_succ_self _) hw.toLayout (Env.anchorRoot Γ Ω (Env.freshOut Γ)) id hfix₀
  rw [BC.Ty.substLifetimes_id] at hL
  have hρw := hw.substLifetimes (Env.anchorRoot Γ Ω (Env.freshOut Γ))
  exact hL.subtypeRecCS hD .regular Δ Θ ∅ hρw.closed hw.closed hρw.toL hw.toL

/-- **Subtyping reflects from `Γ^Ω` to `Γ`** between hidden-free well-formed types. -/
theorem BC.Subtype.unhctx_m462I {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} (hD : D.WellFormed)
    (hnd : Ω.hidden.Nodup) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hup : ∀ β ∈ Γ.live, ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.reach {β} →
      BC.LftLe Γ (some β) (some c.longer)) {τ₀ τ₁ : BC.Ty}
    (h₀ : ∀ y ∈ Ω.hidden, y ∉ τ₀.lifetimes) (h₁ : ∀ y ∈ Ω.hidden, y ∉ τ₁.lifetimes)
    (hw₀ : τ₀.WellFormed D Δ) (hw₁ : τ₁.WellFormed D Δ)
    (h : BC.Subtype D Δ (Env.hctx Γ Ω) ∅ τ₀ τ₁) : BC.Subtype D Δ Γ ∅ τ₀ τ₁ := by
  obtain ⟨hm, hfix⟩ := Env.hctx_morph_m462I hnd hX hup
  have hc := h.collapse hm
  rw [Finset.image_empty] at hc
  exact BC.SubtypeM.trans (BC.Ty.collapse_roundtrip_m462I (Θ := Γ) hD hfix h₀ hw₀).2
    (BC.SubtypeM.trans hc (BC.Ty.collapse_roundtrip_m462I (Θ := Γ) hD hfix h₁ hw₁).1)

/-- **Forgettability (at `∅`) reflects from `Γ^Ω` to `Γ`** for a hidden-free well-formed type. -/
theorem BC.Forgettable.unhctx_m462I {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hD : D.WellFormed) (hnd : Ω.hidden.Nodup) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hup : ∀ β ∈ Γ.live, ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.reach {β} →
      BC.LftLe Γ (some β) (some c.longer))
    {inside : Bool} {τ : BC.Ty} (hfree : ∀ y ∈ Ω.hidden, y ∉ τ.lifetimes)
    (hw : τ.WellFormed D Δ) (h : BC.Forgettable D Δ (Env.hctx Γ Ω) ∅ inside τ) :
    BC.Forgettable D Δ Γ ∅ inside τ := by
  obtain ⟨hm, hfix⟩ := Env.hctx_morph_m462I hnd hX hup
  have hc := h.collapse hm
  rw [Finset.image_empty] at hc
  exact .subtype (BC.Ty.collapse_roundtrip_m462I (Θ := Γ) hD hfix hfree hw).2 hc

/-- Deadness of a non-hidden lifetime is the same in `Γ` and `Γ^Ω`. -/
theorem BC.LftDead.unhctx_iff_m462I {Γ : BC.LftCtx} {Ω : Env} {a : Option Lifetime}
    (ha : ∀ y ∈ Ω.hidden, a ≠ some y) : BC.LftDead (Env.hctx Γ Ω) a ↔ BC.LftDead Γ a := by
  constructor
  · intro h
    cases h with
    | emptyDead he => exact .emptyDead he
    | dead he hn => exact .dead he fun hl => hn (Finset.mem_union_left _ hl)
  · intro h
    cases h with
    | emptyDead he => exact .emptyDead he
    | dead he hn =>
        refine .dead he fun hl => ?_
        rcases Finset.mem_union.mp hl with hl | hl
        · exact hn hl
        · exact ha _ (List.mem_toFinset.mp hl) he

set_option maxHeartbeats 1600000 in
/-- **(m462I) BC endability reflects from `Γ^Ω` to `Γ`** for a hidden-free well-formed type, when the
    hidden list is duplicate-free and no hidden lifetime is live in `Γ`. -/
theorem BC.Ty.Endable.unhctx_m462I {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hD : D.WellFormed) (hnd : Ω.hidden.Nodup) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hup : ∀ β ∈ Γ.live, ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.reach {β} →
      BC.LftLe Γ (some β) (some c.longer)) {τ : BC.Ty}
    (h : τ.Endable D Δ (Env.hctx Γ Ω)) :
    (∀ y ∈ Ω.hidden, y ∉ τ.lifetimes) → τ.WellFormed D Δ → τ.Endable D Δ Γ := by
  induction h with
  | lit hv => exact fun _ _ => .lit hv
  | var hv => exact fun _ _ => .var hv
  | tuple hv _ ih =>
      intro hf hw
      subst hv
      refine .tuple rfl fun i hi => ih i hi (fun y hy hm => hf y hy ?_)
        (BC.Ty.WellFormed.tuple_iff.mp hw _ (List.getElem_mem hi))
      simp only [BC.Ty.lifetimes]
      exact BC.Tys.lifetimes_subset_foldl (List.getElem_mem hi) hm
  | @mutBorrow v α τ_p τ_c hv hd _ ih =>
      intro hf hw
      subst hv
      have hw' := BC.Ty.WellFormed.mutBorrow_iff.mp hw
      have hα : ∀ y ∈ Ω.hidden, α ≠ some y := fun y hy he => hf y hy (by
        subst he; simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
      refine .mutBorrow rfl (fun hd' => BC.Subtype.unhctx_m462I hD hnd hX hup
        (fun y hy hm => hf y hy (by simp [BC.Ty.lifetimes, hm]))
        (fun y hy hm => hf y hy (by simp [BC.Ty.lifetimes, hm])) hw'.2.2.1 hw'.2.1
        (hd ((BC.LftDead.unhctx_iff_m462I hα).mpr hd')))
        (ih (fun y hy hm => hf y hy (by simp [BC.Ty.lifetimes, hm])) hw'.2.2.1)
  | shrBorrow hv => exact fun _ _ => .shrBorrow hv
  | mutLoan hv _ ih =>
      intro hf hw
      subst hv
      exact .mutLoan rfl (ih (fun y hy hm => hf y hy (by simp [BC.Ty.lifetimes, hm]))
        (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoan hv _ ih =>
      intro hf hw
      subst hv
      exact .shrLoan rfl (ih (fun y hy hm => hf y hy (by simp [BC.Ty.lifetimes, hm]))
        (BC.Ty.WellFormed.shrLoan_iff.mp hw).1)
  | @resBorrow v α β τ_p τ_f hv _ hd ih =>
      intro hf hw
      subst hv
      have hw' := BC.Ty.WellFormed.resBorrow_iff.mp hw
      have hβ : ∀ y ∈ Ω.hidden, β ≠ some y := fun y hy he => hf y hy (by
        subst he; simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
      exact .resBorrow rfl (ih (fun y hy hm => hf y hy (by simp [BC.Ty.lifetimes, hm])) hw'.2.1)
        (fun hd' => BC.Subtype.unhctx_m462I hD hnd hX hup
          (fun y hy hm => hf y hy (by simp [BC.Ty.lifetimes, hm]))
          (fun y hy hm => hf y hy (by simp [BC.Ty.lifetimes, hm])) hw'.2.1 hw'.2.2.1
          (hd ((BC.LftDead.unhctx_iff_m462I hβ).mpr hd')))
  | @resLoan v α β τ_p τ_c τ_f hv _ _ hd ihc ihf =>
      intro hf hw
      subst hv
      have hw' := BC.Ty.WellFormed.resLoan_iff.mp hw
      have hα : ∀ y ∈ Ω.hidden, α ≠ some y := fun y hy he => hf y hy (by
        subst he; simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
      have hmb : (BC.Ty.mutBorrow α τ_p τ_c).WellFormed D Δ :=
        BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hw'.1, hw'.2.2.1, hw'.2.2.2.1, by simp⟩
      refine .resLoan rfl (ihc (fun y hy hm => hf y hy (by simp [BC.Ty.lifetimes, hm]))
          hw'.2.2.2.1)
        (ihf (fun y hy hm => hf y hy (by simp [BC.Ty.lifetimes, hm])) hw'.2.2.2.2.1)
        (fun hd' => BC.Subtype.unhctx_m462I hD hnd hX hup ?_ ?_ hmb
          (BC.Ty.WellFormed.bot_iff.mpr hmb) (hd ((BC.LftDead.unhctx_iff_m462I hα).mpr hd')))
      · intro y hy hm
        refine hf y hy ?_
        simp only [BC.Ty.lifetimes, Finset.mem_union] at hm ⊢
        exact Or.inl (Or.inl hm)
      · intro y hy hm
        simp [BC.Ty.lifetimes] at hm
  | box hv _ ih =>
      intro hf hw
      subst hv
      exact .box rfl (ih (fun y hy hm => hf y hy (by simpa [BC.Ty.lifetimes] using hm))
        (BC.Ty.WellFormed.box_iff.mp hw))
  | bot hv => exact fun _ _ => .bot hv
  | fnPtr hv => exact fun _ _ => .fnPtr hv
  | @adtPending v T T_d αs τs hv hd hp hfg =>
      intro hf hw
      subst hv
      obtain ⟨i, hi, hdi⟩ := hp
      refine .adtPending rfl hd ⟨i, hi, ?_⟩ (BC.Forgettable.unhctx_m462I hD hnd hX hup hf hw hfg)
      exact (BC.LftDead.unhctx_iff_m462I fun y hy he => hf y hy (by
        simp only [BC.Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
          List.mem_map]
        refine Or.inl ⟨_, ⟨αs[i], List.getElem_mem hi, rfl⟩, ?_⟩
        simp [he, BC.LftVar.ofOpt, BC.LftVar.toFree?])).mp hdi
  | @adt v T T_d αs τs hv hd hnp _ ih =>
      intro hf hw
      subst hv
      refine .adt rfl hd (fun ⟨i, hi, hdi⟩ => hnp ⟨i, hi, ?_⟩) fun j hj hfj =>
        ih j hj hfj (fun y hy hm => hf y hy ?_)
          ((BC.Ty.WellFormed.adt_iff.mp hw).2.1 _ (List.getElem_mem hj))
      · exact (BC.LftDead.unhctx_iff_m462I fun y hy he => hf y hy (by
          simp only [BC.Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
            List.mem_map]
          refine Or.inl ⟨_, ⟨αs[i], List.getElem_mem hi, rfl⟩, ?_⟩
          simp [he, BC.LftVar.ofOpt, BC.LftVar.toFree?])).mpr hdi
      · simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact Or.inr (BC.Tys.lifetimes_subset_foldl (List.getElem_mem hj) hm)
  | cons hv _ ih =>
      intro hf hw
      subst hv
      refine .cons rfl fun k hk => ih k hk (fun y hy hm => hf y hy ?_) ?_
      · simp only [BC.Ty.lifetimes]
        exact BC.Tys.lifetimes_subset_foldl (List.getElem_mem hk) hm
      · exact (BC.Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)
  | symbolic hv => exact fun _ _ => .symbolic hv
  | ifThenElse hv _ _ ih₀ ih₁ =>
      intro hf hw
      subst hv
      have hw' := BC.Ty.WellFormed.ifThenElse_iff.mp hw
      exact .ifThenElse rfl
        (ih₀ (fun y hy hm => hf y hy (by simp [BC.Ty.lifetimes, hm])) hw'.2.1)
        (ih₁ (fun y hy hm => hf y hy (by simp [BC.Ty.lifetimes, hm])) hw'.2.2)
  | variants hv _ ih =>
      intro hf hw
      subst hv
      refine .variants rfl fun n υs hn k hk => ih n υs hn k hk (fun y hy hm => hf y hy ?_)
        ((BC.Ty.WellFormed.variants_inv hw).2 n υs hn k hk)
      exact BC.Ty.mem_lifetimes_variants.mpr
        ⟨υs, BC.Variants.lookup_mem hn, υs[k], List.getElem_mem hk, hm⟩

/-- **(m462I) `BC.EndableUnhctx_m459I` holds** wherever the hidden list is duplicate-free and no
    hidden lifetime is live in `Γk` — e.g. from `Env.HiddenWfEnd Γ Α Ω` (or `Env.HiddenWf`) at
    `Γk = kill(Γ, Α)` (`kill` only removes live lifetimes). -/
theorem BC.endableUnhctx_m462I {Δ : TyVarCtx} {Γk : BC.LftCtx} {Ω : Env} (hD : D.WellFormed)
    (hnd : Ω.hidden.Nodup) (hX : ∀ x ∈ Ω.hidden, x ∉ Γk.live)
    (hup : ∀ β ∈ Γk.live, ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.reach {β} →
      BC.LftLe Γk (some β) (some c.longer)) :
    BC.EndableUnhctx_m459I D Δ Γk Ω :=
  fun _ hfree hw h => BC.Ty.Endable.unhctx_m462I hD hnd hX hup h hfree hw

open Classical in
/-- The use's form: from `hidden_wf_end(Γ, Α, Ω)` and the upward-constraint reachability
    invariant (`Env.UpWf.2.2`). -/
theorem BC.endableUnhctx_of_hiddenWfEnd_m462I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hD : D.WellFormed) (hh : Env.HiddenWfEnd Γ Alpha Ω)
    (hup : ∀ β ∈ Γ.live, ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.reach {β} →
      BC.LftLe Γ (some β) (some c.longer)) :
    BC.EndableUnhctx_m459I D Δ (Γ.kill Alpha) Ω := by
  refine BC.endableUnhctx_m462I hD hh.1 (fun x hx hl => ?_) (fun β hβ c hc hr =>
    (hup β (Finset.mem_filter.mp hβ).1 c hc hr).killSet_mono Alpha)
  have hlΓ : x ∈ Γ.live := (Finset.mem_filter.mp hl).1
  have hm : x ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx, by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hlΓ⟩
  rw [hh.2.1] at hm
  simp at hm


/-! ### The LLBCα context-gap class is EMPTY (R5f (2)) -/

/-- **(m462I) LLBCα endability of a value whose BC view is hidden-free reflects from `kill(Γ, Α)^Ω` to
    `kill(Γ, Α)`**: LLBCα → BC (`Value.Endable.toBC`), the BC reflection above, BC → LLBCα
    (`Value.Endable.of_toBC`). With `Env.SimInvariant.endable_hctx_m384A` (the forward direction) the two
    contexts decide the SAME named roots at every End state with `hidden_wf_end`: no root is endable in
    `kill(Γ, Α)^Ω` and not in `kill(Γ, Α)`. -/
theorem Value.Endable.unhctx_m462I {Δ : TyVarCtx} {Γ Γwf : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Α : BC.LftSet} {ad : Bool} {v : Value} (hD : D.WellFormed)
    (hh : Env.HiddenWfEnd Γ Alpha Ω)
    (hup : ∀ β ∈ Γ.live, ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.reach {β} →
      BC.LftLe Γ (some β) (some c.longer))
    (hfree : ∀ y ∈ Ω.hidden, y ∉ v.toBC.lifetimes)
    (hwbc : v.toBC.WellFormed D Δ.toBC) (hwf : v.WellFormed D Δ Γwf Α ad)
    (hFrozenSubset : Γwf.frozen ⊆ Γ.frozen) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (h : v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)) : v.Endable D Δ (Γ.kill Alpha) := by
  have h' : v.Endable D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) := by
    rw [BC.LftCtx.killSet_empty]; exact h
  have hbc := Value.Endable.toBC hwf h'
  rw [BC.LftCtx.killSet_empty] at hbc
  exact Value.Endable.of_toBC rfl hFrozenSubset hwf hgroup
    (BC.endableUnhctx_of_hiddenWfEnd_m462I hD hh hup _ hfree hwbc hbc)


/-- **(m462I) At every End entry (the state of `Env.SimInvariant.endable_hctx_m384A`), a named
    current-frame root endable in `kill(Γ, Α)^Ω` is endable in `kill(Γ, Α)`** — the converse of
    `Env.SimInvariant.endable_hctx_m384A`, same hypotheses. So the class "endable in `kill^Ω`, not in
    `kill`" (m459I cp. 4) is EMPTY: at a position, `¬ RelPos` ⇒ the root there is endable in `kill`. -/
theorem Env.SimInvariant.endable_unhctx_m462I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) {x : String} {v : Value}
    (hmem : (BC.Binder.named x, v) ∈ Ω.curFrame.bindings)
    (h : v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)) : v.Endable D Δ (Γ.kill Alpha) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hhw0 : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup0 : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hhw : Env.HiddenWfEnd Γ Alpha Ω :=
    hhw0.toEnd Alpha (hinv.anchorsContained_end hhw0.not_live hup0 Alpha hup_live)
  have hmemΩ : (BC.Binder.named x, v) ∈ Ω.bindings := by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_left _ hmem
  have hwfv := (hinv.wellFormed_killSet hgroup hup_live).bindingsWf _ hmemΩ
  have hfree : ∀ a ∈ Ω.hidden, a ∉ v.toBC.lifetimes := fun a ha hm => by
    have hin : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hm⟩
    rw [hhw.2.2.1 x v hmemΩ] at hin
    simp at hin
  have h' : v.Endable D Δ ((Env.hctx (Γ.kill Alpha) Ω).kill ∅) := by
    rw [BC.LftCtx.killSet_empty]; exact h
  have hbc := Value.Endable.toBC hwfv h'
  rw [BC.LftCtx.killSet_empty] at hbc
  have hbc' := BC.endableUnhctx_of_hiddenWfEnd_m462I (Δ := Δ) hD hhw hup0.2.2 _ hfree
    (hwfv.weak hD).toBCWF hbc
  have hvf : Env.VarPayloadsFrozen Γ Ω := by simpa [Env.consAnonList] using hinv.varFrozen
  refine Value.Endable.of_toBC_vars rfl (fun w hw _ => ?_) hwfv hgroup hbc'
  obtain ⟨name, P, hr⟩ := Call.mem_payloads_read v hw
  exact hvf _ hmemΩ hr


end BorrowCheck.LLBCA

end

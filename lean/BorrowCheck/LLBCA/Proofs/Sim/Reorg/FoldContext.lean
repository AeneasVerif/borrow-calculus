module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UpWf
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.FreshBelowExtend
public import BorrowCheck.BC.EvalRvalue

/-!
# The lifetime context of a hide (P1)

BC Reorg-Fold / LLBCα Reorg-Fold hides lifetimes `γ⃗` that are live, not frozen, and have no
incoming non-reflexive constraints, moving to `kill(Γ, γ⃗)` with outgoing constraints `U` moved to
`Ω'.up`. LLBCα checks its environment-level judgements in `Env.hctx Γ Ω`. Once reflexive
constraints on `γ⃗` are dropped (an equivalent context `Γ₀ = hideBase Γ γ⃗ = extendUp (kill Γ γ⃗) γ⃗ U`,
reached by Reorg-Equiv), hiding `γ⃗` and moving `U` into `Ω'.up` leaves `Env.hctx` *unchanged*:
`Env.hctx (kill(Γ, γ⃗)) (Ω_w.withUp (Ω.up ∪ U)) = Env.hctx (hideBase Γ γ⃗) Ω`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The lifetimes below a `γ` with no incoming non-reflexive constraints are `γ` and the dead ones. -/
theorem BC.LftLe.eq_or_dead_of_le_noIn {Γ : BC.LftCtx} {γ : Lifetime}
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ≠ γ) :
    ∀ {a b : Option Lifetime}, BC.LftLe Γ a b → b = some γ → a = some γ ∨ BC.LftDead Γ a := by
  intro a b h
  induction h with
  | refl h => intro hb; exact .inl (h.trans hb)
  | @assum x y hxy =>
      intro hb
      cases hb
      by_cases hne : x = γ
      · exact .inl (by rw [hne])
      · exact (hc _ hxy hne rfl).elim
  | trans h₁ h₂ ih₁ ih₂ =>
      intro hb
      rcases ih₂ hb with hm | hm
      · exact ih₁ hm
      · exact .inr (hm.leDead h₁)
  | deadLe hd => intro _; exact .inr hd

/-- The lifetimes above a live `γ` with no outgoing non-reflexive constraints are `γ` itself. -/
theorem BC.LftLe.eq_of_ge_unconstrained {Γ : BC.LftCtx} {γ : Lifetime}
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ≠ γ ∧ c.longer ≠ γ)
    (hγ : γ ∈ Γ.live) :
    ∀ {a b : Option Lifetime}, BC.LftLe Γ a b → a = some γ → b = some γ := by
  intro a b h
  induction h with
  | refl h => intro ha; exact h ▸ ha
  | @assum x y hxy =>
      intro ha
      cases ha
      by_cases hne : γ = y
      · rw [← hne]
      · exact ((hc _ hxy hne).1 rfl).elim
  | trans _ _ ih₁ ih₂ => intro ha; exact ih₂ (ih₁ ha)
  | deadLe hd =>
      intro ha
      subst ha
      cases hd with
      | dead hdeq hn => cases hdeq; exact (hn hγ).elim
      | emptyDead hdeq => cases hdeq

section
variable {Γ : BC.LftCtx} {γs : List Lifetime}

/-- The context of a hide: `γ⃗` live, not frozen, with no incoming non-reflexive constraints. -/
structure HideCtx (Γ : BC.LftCtx) (γs : List Lifetime) : Prop where
  live : γs.toFinset ⊆ Γ.live
  notFrozen : γs.toFinset ∩ Γ.frozen = ∅
  noIn : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ∉ γs.toFinset

/-- Outgoing non-reflexive constraints from `γs` in `Γ` (moved into `Ω'.up` by Fold / Forget-MB). -/
noncomputable def HideCtx.upOut (Γ : BC.LftCtx) (γs : List Lifetime) : Finset BC.LftConstraint :=
  Γ.constraints.filter (fun c => c.shorter ∈ γs.toFinset ∧ c.longer ≠ c.shorter)

theorem HideCtx.noIn_mem (h : HideCtx Γ γs) {γ : Lifetime} (hγ : γ ∈ γs) :
    ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ≠ γ :=
  fun c hc hne he => h.noIn c hc hne (he ▸ List.mem_toFinset.mpr hγ)

/-- A live lifetime below a hidden one is that one. -/
theorem HideCtx.below (h : HideCtx Γ γs) {x : Lifetime} (hx : x ∈ Γ.live) :
    (∃ γ ∈ γs.toFinset, BC.LftLe Γ (some x) (some γ)) ↔ x ∈ γs := by
  constructor
  · rintro ⟨γ, hγ, hle⟩
    have hγ' := List.mem_toFinset.mp hγ
    rcases BC.LftLe.eq_or_dead_of_le_noIn (h.noIn_mem hγ') hle rfl with he | hd
    · cases he; exact hγ'
    · cases hd with
      | dead hdeq hn => cases hdeq; exact (hn hx).elim
      | emptyDead hdeq => cases hdeq
  · intro hxγ
    exact ⟨x, List.mem_toFinset.mpr hxγ, .reflOld rfl⟩

theorem HideCtx.mem_kill_live (h : HideCtx Γ γs) {x : Lifetime} :
    x ∈ (Γ.kill γs.toFinset).live ↔ x ∈ Γ.live ∧ x ∉ γs := by
  simp only [BC.LftCtx.kill, Finset.mem_filter]
  constructor
  · rintro ⟨hx, hn⟩
    exact ⟨hx, fun hxγ => hn ((h.below hx).mpr hxγ)⟩
  · rintro ⟨hx, hn⟩
    exact ⟨hx, fun hb => hn ((h.below hx).mp hb)⟩

theorem HideCtx.kill_frozen (h : HideCtx Γ γs) :
    (Γ.kill γs.toFinset).frozen = Γ.frozen := by
  ext x
  simp only [BC.LftCtx.kill, Finset.mem_filter, and_iff_left_iff_imp]
  intro hx hb
  have hxl := Γ.frozenLive hx
  have hxγ := (h.below hxl).mp hb
  have : x ∈ γs.toFinset ∩ Γ.frozen :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxγ, hx⟩
  rw [h.notFrozen] at this
  simp at this

theorem HideCtx.mem_kill_constraints (h : HideCtx Γ γs) {c : BC.LftConstraint} :
    c ∈ (Γ.kill γs.toFinset).constraints ↔
      c ∈ Γ.constraints ∧ c.shorter ∉ γs ∧ c.longer ∉ γs := by
  simp only [BC.LftCtx.kill, Finset.mem_filter]
  constructor
  · rintro ⟨hc, hn⟩
    refine ⟨hc, fun hs => hn ⟨c.shorter, List.mem_toFinset.mpr hs, .inl (.reflOld rfl)⟩,
      fun hl => hn ⟨c.longer, List.mem_toFinset.mpr hl, .inr (.reflOld rfl)⟩⟩
  · rintro ⟨hc, hs, hl⟩
    refine ⟨hc, ?_⟩
    rintro ⟨γ, hγ, hb | hb⟩
    · exact hs ((h.below (Γ.liveValid c hc).1).mp ⟨γ, hγ, hb⟩)
    · exact hl ((h.below (Γ.liveValid c hc).2).mp ⟨γ, hγ, hb⟩)

/-- BC endability only depends on the lifetime context up to equivalence. -/
theorem BC.Ty.Endable.of_ctxLe {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    (h₁ : BC.Ctx.Le Γ Γ') (h₂ : BC.Ctx.Le Γ' Γ) {τ : BC.Ty}
    (h : τ.Endable D Δ Γ) : τ.Endable D Δ Γ' := by
  induction h with
  | lit hv => exact .lit hv
  | var hv => exact .var hv
  | tuple hv _ ih => exact .tuple hv ih
  | mutBorrow hv hd _ ih => exact .mutBorrow hv (fun hd' => (hd (h₂.lftDead hd')).mono h₁) ih
  | shrBorrow hv => exact .shrBorrow hv
  | mutLoan hv _ ih => exact .mutLoan hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | resBorrow hv _ hd ih => exact .resBorrow hv ih (fun hd' => (hd (h₂.lftDead hd')).mono h₁)
  | resLoan hv _ _ hd ihc ihf =>
      exact .resLoan hv ihc ihf (fun hd' => (hd (h₂.lftDead hd')).mono h₁)
  | box hv _ ih => exact .box hv ih
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | adtPending hv hd hp hf =>
      obtain ⟨i, hi, hdi⟩ := hp
      exact .adtPending hv hd ⟨i, hi, h₁.lftDead hdi⟩ (hf.mono h₁)
  | adt hv hd hnp _ ih =>
      exact .adt hv hd (fun ⟨i, hi, hdi⟩ => hnp ⟨i, hi, h₂.lftDead hdi⟩) ih
  | cons hv _ ih => exact .cons hv ih
  | symbolic hv => exact .symbolic hv
  | ifThenElse hv _ _ ih₀ ih₁ => exact .ifThenElse hv ih₀ ih₁
  | variants hv _ ih => exact .variants hv ih

theorem HideCtx.upOut_valid (h : HideCtx Γ γs) :
    ∀ c ∈ HideCtx.upOut Γ γs,
      c.shorter ∈ γs.toFinset ∧ c.longer ∈ (Γ.kill γs.toFinset).live := by
  intro c hc
  obtain ⟨hcΓ, hcs, hne⟩ := Finset.mem_filter.mp hc
  exact ⟨hcs, h.mem_kill_live.mpr ⟨(Γ.liveValid c hcΓ).2,
    fun hl => h.noIn c hcΓ (Ne.symm hne) (List.mem_toFinset.mpr hl)⟩⟩

/-- `Γ₀ = extendUp (kill(Γ, γ⃗)) γ⃗ (HideCtx.upOut Γ γ⃗)`: drops ONLY reflexive constraints
    `⟨γ, γ⟩` (`γ ∈ γ⃗`), keeping all outgoing non-reflexive constraints `HideCtx.upOut Γ γ⃗`. -/
noncomputable def hideBase (Γ : BC.LftCtx) (γs : List Lifetime) : BC.LftCtx :=
  extendUp (Γ.kill γs.toFinset) γs (HideCtx.upOut Γ γs)

theorem HideCtx.base_live (h : HideCtx Γ γs) {x : Lifetime} :
    x ∈ (hideBase Γ γs).live ↔ x ∈ Γ.live := by
  rw [hideBase, extendUp_live h.upOut_valid, Finset.mem_union, List.mem_toFinset, h.mem_kill_live]
  constructor
  · rintro (⟨hx, -⟩ | hx)
    · exact hx
    · exact h.live (List.mem_toFinset.mpr hx)
  · intro hx
    by_cases hxγ : x ∈ γs
    · exact .inr hxγ
    · exact .inl ⟨hx, hxγ⟩

theorem HideCtx.base_frozen (h : HideCtx Γ γs) : (hideBase Γ γs).frozen = Γ.frozen := by
  unfold hideBase extendUp
  rw [BC.LftCtx.extend_eq_killSet]
  have hk : (Γ.kill γs.toFinset).extendKilled γs
      ((HideCtx.upOut Γ γs).toList.map fun c => ⟨some c.shorter, some c.longer⟩) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨_, c', hc', _, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨d, hdU, rfl⟩ := List.mem_map.mp hc'
    exact BC.LftDead.not_live hd
      (Finset.mem_union_left _ (h.upOut_valid d (Finset.mem_toList.mp hdU)).2)
  rw [hk, BC.LftCtx.killSet_empty]
  exact h.kill_frozen

theorem HideCtx.mem_base_constraints (h : HideCtx Γ γs) {c : BC.LftConstraint} :
    c ∈ (hideBase Γ γs).constraints ↔ c ∈ Γ.constraints ∧ c.longer ∉ γs := by
  rw [hideBase, mem_extendUp_constraints h.upOut_valid, h.mem_kill_constraints,
    HideCtx.upOut, Finset.mem_filter]
  constructor
  · rintro (⟨hc, _, hl⟩ | ⟨hc, _, hne⟩)
    · exact ⟨hc, hl⟩
    · exact ⟨hc, fun hl => h.noIn c hc (Ne.symm hne) (List.mem_toFinset.mpr hl)⟩
  · rintro ⟨hc, hl⟩
    by_cases hs : c.shorter ∈ γs
    · exact .inr ⟨hc, List.mem_toFinset.mpr hs, fun he => hl (he ▸ hs)⟩
    · exact .inl ⟨hc, hs, hl⟩

theorem HideCtx.upOut_base (h : HideCtx Γ γs) :
    HideCtx.upOut (hideBase Γ γs) γs = HideCtx.upOut Γ γs := by
  ext c
  simp only [HideCtx.upOut, Finset.mem_filter, h.mem_base_constraints]
  constructor
  · rintro ⟨⟨hc, _⟩, hcs, hne⟩
    exact ⟨hc, hcs, hne⟩
  · rintro ⟨hc, hcs, hne⟩
    exact ⟨⟨hc, fun hl => h.noIn c hc (Ne.symm hne) (List.mem_toFinset.mpr hl)⟩, hcs, hne⟩

private theorem dead_iff_of_live {Γ₁ Γ₂ : BC.LftCtx} (hl : ∀ x, x ∈ Γ₁.live ↔ x ∈ Γ₂.live)
    {a : Option Lifetime} : BC.LftDead Γ₁ a → BC.LftDead Γ₂ a := by
  intro hd
  cases hd with
  | dead hdeq hn => cases hdeq; exact .dead rfl fun h => hn ((hl _).mpr h)
  | emptyDead hdeq => cases hdeq; exact .emptyDead rfl

/-- Every outlives relation of `Γ` holds in `Γ₀` (on optional lifetimes). -/
theorem HideCtx.lftLe_base (h : HideCtx Γ γs) {a b : Option Lifetime} (hab : BC.LftLe Γ a b) :
    BC.LftLe (hideBase Γ γs) a b := by
  induction hab with
  | refl he => exact .reflOld he
  | @assum x y hxy =>
      by_cases hne : x = y
      · exact .reflOld (by rw [hne])
      · exact .assum (h.mem_base_constraints.mpr
          ⟨hxy, fun hl => h.noIn _ hxy hne (List.mem_toFinset.mpr hl)⟩)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (dead_iff_of_live (fun x => h.base_live.symm) hd)

/-- `Γ` and `Γ₀` are equivalent contexts (Reorg-Equiv). -/
theorem HideCtx.le_base (h : HideCtx Γ γs) : BC.LftCtx.Le Γ (hideBase Γ γs) :=
  ⟨fun _ hx => (h.base_live).mpr hx, fun _ hx => h.base_frozen ▸ hx,
    fun _ _ hab => h.lftLe_base hab⟩

theorem HideCtx.base_le (h : HideCtx Γ γs) : BC.LftCtx.Le (hideBase Γ γs) Γ := by
  refine ⟨fun x hx => (h.base_live).mp hx, fun x hx => h.base_frozen ▸ hx, ?_⟩
  suffices key : ∀ {a b : Option Lifetime}, BC.LftLe (hideBase Γ γs) a b → BC.LftLe Γ a b from
    fun a b hab => key hab
  intro a b hab
  induction hab with
  | refl he => exact .reflOld he
  | assum hxy => exact .assum (h.mem_base_constraints.mp hxy).1
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (dead_iff_of_live (fun x => h.base_live) hd)

/-- In `Γ₀`, no constraint has its longer side in `γ⃗`. -/
theorem HideCtx.base_hide (h : HideCtx Γ γs) : HideCtx (hideBase Γ γs) γs := by
  refine ⟨fun x hx => h.base_live.mpr (h.live hx), by rw [h.base_frozen]; exact h.notFrozen, ?_⟩
  intro c hc _ hl
  exact (h.mem_base_constraints.mp hc).2 (List.mem_toFinset.mp hl)

/-- Hiding `γ⃗` from `Γ₀` reaches BC's `kill(Γ, γ⃗)`. -/
theorem HideCtx.base_kill (h : HideCtx Γ γs) :
    (hideBase Γ γs).kill γs.toFinset = Γ.kill γs.toFinset := by
  have h₀ := h.base_hide
  apply BC.LftCtx.ext
  · ext x
    rw [h₀.mem_kill_live, h.mem_kill_live, h.base_live]
  · rw [h₀.kill_frozen, h.base_frozen, h.kill_frozen]
  · ext c
    rw [h₀.mem_kill_constraints, h.mem_kill_constraints, h.mem_base_constraints]
    tauto

/-- Live lifetimes of `kill(Γ, γ⃗) ∪ {Y, ∅}` and `Γ₀ ∪ {X, ∅}` match whenever `Y` holds `X` and `γ⃗`. -/
theorem HideCtx.kill_extend_live (h : HideCtx Γ γs) {X Y : List Lifetime}
    (hXY : ∀ a, a ∈ Y ↔ a ∈ X ∨ a ∈ γs) :
    ((Γ.kill γs.toFinset).extend Y []).live = ((hideBase Γ γs).extend X []).live := by
  ext x
  rw [BC.LftCtx.extend_nil_live, BC.LftCtx.extend_nil_live, h.mem_kill_live, h.base_live, hXY]
  constructor
  · rintro (⟨hx, -⟩ | hx | hx)
    · exact .inl hx
    · exact .inr hx
    · exact .inl (h.live (List.mem_toFinset.mpr hx))
  · rintro (hx | hx)
    · by_cases hxγ : x ∈ γs
      · exact .inr (.inr hxγ)
      · exact .inl ⟨hx, hxγ⟩
    · exact .inr (.inl hx)

/-- Frozen lifetimes of `kill(Γ, γ⃗) ∪ {Y, ∅}` and `Γ₀ ∪ {X, ∅}` match. -/
theorem HideCtx.kill_extend_frozen (h : HideCtx Γ γs) (X Y : List Lifetime) :
    ((Γ.kill γs.toFinset).extend Y []).frozen = ((hideBase Γ γs).extend X []).frozen := by
  rw [BC.LftCtx.extend_nil_frozen, BC.LftCtx.extend_nil_frozen, h.kill_frozen, h.base_frozen]

/-- `Γ` is a weakening of `Γ₀` and conversely (`BC.Ctx.Le`). -/
theorem HideCtx.ctxLe_base (h : HideCtx Γ γs) : BC.Ctx.Le Γ (hideBase Γ γs) :=
  ⟨fun _ hc => h.le_base.2.2 _ _ (.assum hc),
    fun _ hx => .dead rfl fun hl => hx (h.base_live.mp hl)⟩

theorem HideCtx.ctxLe_of_base (h : HideCtx Γ γs) : BC.Ctx.Le (hideBase Γ γs) Γ :=
  ⟨fun _ hc => .assum (h.mem_base_constraints.mp hc).1,
    fun _ hx => .dead rfl fun hl => hx (h.base_live.mpr hl)⟩

/-- `Γ₀` is `extendUp (kill(Γ, γ⃗)) γ⃗ (upOut Γ γ⃗)`, with `γ⃗` not live in `kill(Γ, γ⃗)`. -/
theorem HideCtx.not_live_kill (h : HideCtx Γ γs) {x : Lifetime} (hx : x ∈ γs) :
    x ∉ (Γ.kill γs.toFinset).live := fun hl => (h.mem_kill_live.mp hl).2 hx

/-- The frozen-only context of `hideBase Γ γ⃗` equals that of `kill(Γ, γ⃗)`. -/
theorem HideCtx.frozenOnly_base (h : HideCtx Γ γs) :
    (hideBase Γ γs).frozenOnly = (Γ.kill γs.toFinset).frozenOnly := by
  have hfr : (hideBase Γ γs).frozen = (Γ.kill γs.toFinset).frozen := by
    rw [h.base_frozen, h.kill_frozen]
  have hsubC : (Γ.kill γs.toFinset).constraints ⊆ (hideBase Γ γs).constraints :=
    fun d hd => (mem_extendUp_constraints h.upOut_valid).mpr (.inl hd)
  apply BC.LftCtx.ext
  · simp only [BC.LftCtx.frozenOnly, hfr]
  · simp only [BC.LftCtx.frozenOnly, hfr]
  · ext c
    simp only [BC.LftCtx.frozenOnly, hfr, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab, rfl⟩, hle⟩
      have ha : a ∈ (Γ.kill γs.toFinset).live :=
        (Γ.kill γs.toFinset).frozenLive (Finset.mem_product.mp hab).1
      exact ⟨⟨⟨a, b⟩, hab, rfl⟩,
        BC.LftLe.extendUp_of_live h.upOut_valid (fun _ hx => h.not_live_kill hx) hle a rfl ha⟩
    · rintro ⟨⟨⟨a, b⟩, hab, rfl⟩, hle⟩
      have ha : a ∈ (Γ.kill γs.toFinset).live :=
        (Γ.kill γs.toFinset).frozenLive (Finset.mem_product.mp hab).1
      exact ⟨⟨⟨a, b⟩, hab, rfl⟩, BC.LftLe.of_constraints_live hsubC hle a rfl ha⟩

/-- Type-variable well-formedness transfers from `hideBase Γ γ⃗` to `kill(Γ, γ⃗)`. -/
theorem HideCtx.tyVarCtx_kill (h : HideCtx Γ γs) {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hty : TyVarCtx.WellFormed D Δ (hideBase Γ γs)) :
    TyVarCtx.WellFormed D Δ (Γ.kill γs.toFinset) := by
  have hfr : (hideBase Γ γs).frozen = (Γ.kill γs.toFinset).frozen := by
    rw [h.base_frozen, h.kill_frozen]
  refine hty.withLifetimes
    (fun ht => BC.Ty.AllFrozen.mono (by rw [hfr]) (hty.frozen ht)) (fun hc => ?_)
  obtain ⟨τ, ht, hf⟩ := hty.forget hc
  exact ⟨τ, ht, h.frozenOnly_base ▸ hf⟩

/-- BC place evaluation only reads the live lifetimes and the derivable inclusions of the
    context, so it transfers between equivalent contexts with the same live lifetimes. -/
theorem bcAccess_congr_ctx {Γ Γ' : BC.LftCtx} (hl : ∀ x, x ∈ Γ.live ↔ x ∈ Γ'.live)
    (hle : ∀ a b, BC.LftLe Γ a b → BC.LftLe Γ' a b) {τ τ' : BC.Ty} {ps : List BC.Proj}
    {k : BC.Capa} {Pi : BC.PathElems} (h : BC.Ty.PlaceProj Γ τ ps k τ' Pi) :
    BC.Ty.PlaceProj Γ' τ ps k τ' Pi := by
  have hdead : ∀ {a : Option Lifetime}, BC.LftDead Γ a → BC.LftDead Γ' a := by
    intro a hd
    cases hd with
    | dead hdeq hn => cases hdeq; exact .dead rfl fun h' => hn ((hl _).mpr h')
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  induction h with
  | base h₁ h₂ h₃ => exact .baseOld h₁ h₂ h₃
  | derefBox h₁ h₂ h₃ _ ih => exact .derefBox h₁ h₂ h₃ ih
  | derefMutBorrow h₁ h₂ h₃ hk _ ih =>
      refine .derefMutBorrowOld h₁ h₂ h₃ ?_ ih
      rcases hk with hk | hk | hk | ⟨β, hk, hβ⟩
      · exact .inl hk
      · exact .inr (.inl hk)
      · exact .inr (.inr (.inl hk))
      · exact .inr (.inr (.inr ⟨β, hk, hle _ _ hβ⟩))
  | derefShrBorrow h₁ h₂ h₃ hk _ ih =>
      refine .derefShrBorrowOld h₁ h₂ h₃ ?_ ih
      rcases hk with hk | ⟨β, hk, hβ⟩
      · exact .inl hk
      · exact .inr ⟨β, hk, hle _ _ hβ⟩
  | enterMutLoan h₁ hd h₂ h₃ _ ih => exact .enterMutLoanOld h₁ (hdead hd) h₂ h₃ ih
  | enterShrLoan h₁ hk h₂ h₃ _ ih => exact .enterShrLoanOld h₁ hk h₂ h₃ ih
  | @enterResLoan v τ'' τ_p τ_c τ_f α β ps P ps' Pi k h₁ hα hk h₂ h₃ _ ih =>
      refine .enterResLoanOld h₁ ?_ ?_ h₂ h₃ ih
      · cases α with
        | none => exact hα
        | some a => exact (hl a).mp hα
      · rcases hk with hk | hk | hk | ⟨γ, hk, hγ⟩
        · exact .inl hk
        · exact .inr (.inl hk)
        · exact .inr (.inr (.inl hk))
        · exact .inr (.inr (.inr ⟨γ, hk, hle _ _ hγ⟩))
  | fieldTuple h₁ h₂ h₃ h₄ _ ih => exact .fieldTupleOld h₁ h₂ h₃ h₄ ih
  | fieldCons h₁ h₂ h₃ h₄ _ ih => exact .fieldConsOld h₁ h₂ h₃ h₄ ih

theorem bcEnvAccess_congr_ctx {Γ Γ' : BC.LftCtx} (hl : ∀ x, x ∈ Γ.live ↔ x ∈ Γ'.live)
    (hle : ∀ a b, BC.LftLe Γ a b → BC.LftLe Γ' a b) {Ω : BC.Env} {p : BC.Place} {k : BC.Capa}
    {τ : BC.Ty} {π : BC.Path} (h : BC.Env.PlaceProj Γ Ω p k τ π) : BC.Env.PlaceProj Γ' Ω p k τ π := by
  cases h with
  | base hf hlk ha hπ => exact .baseOld hf hlk (bcAccess_congr_ctx hl hle ha) hπ

end

end BorrowCheck.LLBCA

module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PairingTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RevealPayload
public import BorrowCheck.LLBCA.Proofs.Sim.Overwritable
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccess

/-!
# More facts on the context `Env.hctx Γ Ω` (end phase, calls)

Proof-only companion of `BorrowCheck.LLBCA.Proofs.WfCtx`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- **I6** for an environment with the same `Γ^Ω`: the context of a later environment of the
    same phase, over the context of the first, is the context of the first (twin:
    `Env.hctx_congr`-transport and `Env.hctx_idem`). -/
theorem Env.hctx_hctx_of_hctx_eq (Γ : LftCtx) {Ω₀ Ω : Env}
    (h : Env.hctx (Env.hctx Γ Ω₀) Ω = Env.hctx (Env.hctx Γ Ω₀) Ω₀) :
    Env.hctx (Env.hctx Γ Ω₀) Ω = Env.hctx Γ Ω₀ :=
  (id h).trans (Env.hctx_idem Γ Ω₀)

/-- A context equal to its `Env.hctx` derives the constraints of the latter
    (body-independent). -/
theorem Env.hctx_le_of_eq {Γ : LftCtx} {Ω : Env} (h : Env.hctx Γ Ω = Γ) :
    BC.Ctx.Le (Env.hctx Γ Ω) Γ := by
  rw [h]
  exact BC.Ctx.Le.refl _

/-- A context equal to its `Env.hctx` has the hidden lifetimes live (body-independent). -/
theorem Env.live_of_hctx_eq {Γ : LftCtx} {Ω : Env} (h : Env.hctx Γ Ω = Γ) {x : Lifetime}
    (hx : x ∈ Ω.hidden) : x ∈ Γ.live := by
  have hl := (Env.hctx_live_mem_iff Γ Ω x).2 (Or.inr hx)
  rwa [h] at hl

/-- `pinned_links` of a later environment of the phase, from `Env.PinnedLinksAt` in the context of the
    first (body-independent). -/
theorem Env.PinnedLinksAt.toPinnedLinks_of_hctx_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.PinnedLinksAt D Δ (Env.hctx Γ Ω) Ω')
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.PinnedLinks D Δ Γ Ω' := by
  rw [← hW] at h
  exact h.toPinnedLinks_hctx

open Classical in
/-- From a lifetime of `Γ^Ω`, being ordered below a visible member of `Α` in `Γ^Ω` is being a
    lifetime of `Γ` ordered below a member of `Α` in `Γ` (when `up_wf(Γ, Ω)` holds and no upward
    target is killed by `Α`). -/
theorem Env.hctx_killed_iff {Γ : LftCtx} {Ω : Env} (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hup : Env.UpWf Γ Ω) {Alpha : Finset Lifetime}
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    {x : Lifetime} (hx : x ∈ (Env.hctx Γ Ω).live) :
    (∃ γ ∈ Alpha.filter (· ∉ Ω.hidden), BC.LftLe (Env.hctx Γ Ω) (some x) (some γ)) ↔
      x ∈ Γ.live ∧ ∃ γ ∈ Alpha, BC.LftLe Γ (some x) (some γ) := by
  constructor
  · rintro ⟨γ, hγ, hle⟩
    obtain ⟨hγA, hγh⟩ := Finset.mem_filter.mp hγ
    rw [Env.hctx_live, Finset.mem_union, List.mem_toFinset] at hx
    rcases hx with hx | hx
    · rcases Env.hctx_lftLe_reflect hX hup hle x rfl hx with ⟨y, hy, hym⟩ | h
      · cases hy
        exact absurd hym hγh
      · exact ⟨hx, γ, hγA, h⟩
    · rcases Env.hctx_lftLe_hidden hX hup hle x rfl hx with ⟨y, hy, hym⟩ | ⟨c, hcu, y, hy, hcy⟩
      · cases hy
        exact absurd hym hγh
      · cases hy
        exact absurd ⟨γ, hγA, hcy⟩ (Finset.mem_filter.mp (hup_live c hcu)).2
  · rintro ⟨hx, γ, hγ, hle⟩
    exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, fun hm => hX γ hm (hle.live hx)⟩,
      Env.lftLe_hctx_of_live hle x rfl hx⟩

open Classical in
/-- **I7 twin.** Killing the visible members of `Α` in `Γ^Ω` is `kill(Γ, Α)^Ω` when the hidden
    lifetimes are not live in `Γ`, no frozen lifetime of `Γ` dies, `up_wf(Γ, Ω)` holds, and no
    upward target is killed by `Α`. -/
theorem Env.hctx_killSet_filter {Γ : LftCtx} {Ω : Env} {Alpha : Finset Lifetime}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hfro : BC.NoOutliveFrozen Γ Alpha)
    (hup : Env.UpWf Γ Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω := by
  have hK := fun {x} (hx : x ∈ (Env.hctx Γ Ω).live) =>
    Env.hctx_killed_iff (Alpha := Alpha) hX hup hup_live hx
  have hfroK : (Γ.kill Alpha).frozen = Γ.frozen := by
    ext a
    exact ⟨fun h => (Finset.mem_filter.mp h).1,
      fun h => Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp (hfro a h)).2⟩⟩
  have hhidK : ∀ x ∈ Ω.hidden, ¬ ∃ γ ∈ Alpha.filter (· ∉ Ω.hidden),
      BC.LftLe (Env.hctx Γ Ω) (some x) (some γ) := fun x hx h =>
    hX x hx ((hK (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))).mp h).1
  apply BC.LftCtx.ext
  · ext x
    change x ∈ (Env.hctx Γ Ω).live.filter _ ↔ x ∈ (Env.hctx (Γ.kill Alpha) Ω).live
    rw [Finset.mem_filter, Env.hctx_live, Env.hctx_live, Finset.mem_union, Finset.mem_union,
      List.mem_toFinset]
    constructor
    · rintro ⟨hx, hn⟩
      rcases hx with hx | hx
      · refine .inl (Finset.mem_filter.mpr ⟨hx, fun h => hn ?_⟩)
        exact (hK (Finset.mem_union_left _ hx)).mpr ⟨hx, h⟩
      · exact .inr hx
    · rintro (hx | hx)
      · obtain ⟨hx, hn⟩ := Finset.mem_filter.mp hx
        exact ⟨.inl hx, fun h => hn ((hK (Finset.mem_union_left _ hx)).mp h).2⟩
      · exact ⟨.inr hx, hhidK x hx⟩
  · ext x
    change x ∈ (Env.hctx Γ Ω).frozen.filter _ ↔ x ∈ (Env.hctx (Γ.kill Alpha) Ω).frozen
    rw [Finset.mem_filter, Env.hctx_frozen, Env.hctx_frozen, Env.frz, Env.frz, hfroK]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rcases Finset.mem_union.mp h with h | h
      · intro hk
        have hl := Γ.frozenLive h
        exact (Finset.mem_filter.mp (hfro x h)).2
          ((hK (Finset.mem_union_left _ hl)).mp hk).2
      · exact hhidK x (List.mem_toFinset.mp (Env.reach_subset_hidden Ω Γ.frozen h))
  · ext c
    change c ∈ (Env.hctx Γ Ω).constraints.filter _ ↔ c ∈ (Env.hctx (Γ.kill Alpha) Ω).constraints
    rw [Finset.mem_filter, Env.mem_hctx_constraints, Env.mem_hctx_constraints]
    have hlv : c ∈ (Env.hctx Γ Ω).constraints →
        c.shorter ∈ (Env.hctx Γ Ω).live ∧ c.longer ∈ (Env.hctx Γ Ω).live :=
      fun h => (Env.hctx Γ Ω).liveValid c h
    have hmem : c ∈ (Env.hctx Γ Ω).constraints ↔ c ∈ Γ.constraints ∨
        ((c.shorter, c.longer) ∈ Ω.anchors ∧ (c.shorter ∈ Γ.live ∨ c.shorter ∈ Ω.hidden)) ∨
        (c ∈ Ω.upConstraints ∧ c.shorter ∈ Ω.hidden ∧ c.longer ∈ Γ.live ∧ c.longer ∉ Ω.hidden) :=
      Env.mem_hctx_constraints
    constructor
    · rintro ⟨hc, hn⟩
      obtain ⟨hls, hll⟩ := hlv (hmem.mpr hc)
      have hns : ¬ (c.shorter ∈ Γ.live ∧ ∃ γ ∈ Alpha, BC.LftLe Γ (some c.shorter) (some γ)) :=
        fun h => hn (((hK hls).mpr h).elim fun γ ⟨hγ, h⟩ => ⟨γ, hγ, .inl h⟩)
      have hnl : ¬ (c.longer ∈ Γ.live ∧ ∃ γ ∈ Alpha, BC.LftLe Γ (some c.longer) (some γ)) :=
        fun h => hn (((hK hll).mpr h).elim fun γ ⟨hγ, h⟩ => ⟨γ, hγ, .inr h⟩)
      rcases hc with hc | ⟨ha, hs⟩ | ⟨hcu, hsh, _, hnh⟩
      · obtain ⟨hs, hl⟩ := Γ.liveValid c hc
        refine .inl (Finset.mem_filter.mpr ⟨hc, ?_⟩)
        rintro ⟨γ, hγ, h | h⟩
        · exact hns ⟨hs, γ, hγ, h⟩
        · exact hnl ⟨hl, γ, hγ, h⟩
      · refine .inr (.inl ⟨ha, ?_⟩)
        rcases hs with hs | hs
        · exact .inl (Finset.mem_filter.mpr ⟨hs, fun h => hns ⟨hs, h⟩⟩)
        · exact .inr hs
      · exact .inr (.inr ⟨hcu, hsh, hup_live c hcu, hnh⟩)
    · intro h
      have hc' : c ∈ Γ.constraints ∨
          ((c.shorter, c.longer) ∈ Ω.anchors ∧ (c.shorter ∈ Γ.live ∨ c.shorter ∈ Ω.hidden)) ∨
          (c ∈ Ω.upConstraints ∧ c.shorter ∈ Ω.hidden ∧ c.longer ∈ Γ.live ∧ c.longer ∉ Ω.hidden) := by
        rcases h with h | ⟨ha, hs⟩ | ⟨hcu, hsh, hll, hnh⟩
        · exact .inl (Finset.mem_filter.mp h).1
        · exact .inr (.inl ⟨ha, hs.imp (fun h => (Finset.mem_filter.mp h).1) id⟩)
        · exact .inr (.inr ⟨hcu, hsh, (Finset.mem_filter.mp hll).1, hnh⟩)
      refine ⟨hc', ?_⟩
      obtain ⟨hls, hll⟩ := hlv (hmem.mpr hc')
      rintro ⟨γ, hγ, hle | hle⟩
      · obtain ⟨hs, γ', hγ', h'⟩ := (hK hls).mp ⟨γ, hγ, hle⟩
        rcases h with h | ⟨-, hs' | hs'⟩ | ⟨-, hsh, -⟩
        · exact (Finset.mem_filter.mp h).2 ⟨γ', hγ', .inl h'⟩
        · exact (Finset.mem_filter.mp hs').2 ⟨γ', hγ', h'⟩
        · exact hX _ hs' hs
        · exact hX _ hsh hs
      · obtain ⟨hl, γ', hγ', h'⟩ := (hK hll).mp ⟨γ, hγ, hle⟩
        rcases h with h | ⟨ha, -⟩ | ⟨hcu, -⟩
        · exact (Finset.mem_filter.mp h).2 ⟨γ', hγ', .inr h'⟩
        · exact hX _ (Env.mem_hidden_of_mem_anchors ha) hl
        · exact (Finset.mem_filter.mp (hup_live c hcu)).2 ⟨γ', hγ', h'⟩

/-- `noLifetimeFor` only reads the live lifetimes (twin: `Iff.rfl`). -/
theorem Value.noLifetimeFor.hctx_iff_hctx {Γ : LftCtx} {Ω : Env} {v : Value} :
    v.noLifetimeFor (Env.hctx Γ Ω) ↔ v.noLifetimeFor (Env.hctx Γ Ω) := by
  rfl

/-- The closing `jend`, its value-level transports read in `Env.hctx Γ Ω` (twin: the
    definition of `Env.EndLifetimes`). -/
theorem Env.EndLifetimes.iff_hctx {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω' : Env} :
    Env.EndLifetimes D Γ Ω Ω' ↔ Ω.frames = Ω'.frames ∧
      List.Forall₂ (fun p p' => p.1 = p'.1 ∧
        Value.EndLifetimes D (Env.hctx Γ Ω) p.2 p'.2) Ω.bindings Ω'.bindings ∧
      Ω'.upConstraints = Ω.upConstraints := by
  exact Iff.rfl

/-- `AnchorsDead` only reads the dead lifetimes (twin: `Iff.rfl`). -/
theorem Value.AnchorsDead.hctx_iff_hctx {Γ : LftCtx} {Ω : Env} {v : Value} :
    v.AnchorsDead (Env.hctx Γ Ω) ↔ v.AnchorsDead (Env.hctx Γ Ω) := by
  rfl

/-- The runtime steps of `Reorg-EndLifetimes` deciding deadness in `kill(Γ, Α)^Ω` keep the hidden
    lifetimes (as a set) and `hidden_wf_end(Γ, Α, Ω)`, when each step keeps the contained fold
    anchors: the steps are drawn from a relation `R` of `ReorgEnd` steps keeping them. Its proof only
    reads the live lifetimes of the step context. -/
theorem Env.HiddenWfEnd.reorgEnd_selfref_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env} {R : Env → Env → Prop}
    (hR : ∀ {Ω₁ Ω₂ : Env}, R Ω₁ Ω₂ → DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω₁ Ω₂ ∧
      ∀ K : BC.LftCtx, (∀ x, x ∈ K.live ↔ x ∈ (Env.hctx (Γ.kill Alpha) Ω).live) →
        Env.ContainedStep K Ω₁ Ω₂)
    (hstep : Relation.ReflTransGen R Ω Ω')
    (h : Env.HiddenWfEnd Γ Alpha Ω) :
    (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧ Env.HiddenWfEnd Γ Alpha Ω' := by
  induction hstep with
  | refl => exact ⟨fun _ => Iff.rfl, h⟩
  | @tail Ω₁ _ _ hlast ih =>
      obtain ⟨hmem₁, h₁⟩ := ih
      have hK : ∀ x, x ∈ (Env.hctx (Γ.kill Alpha) Ω₁).live ↔
          x ∈ (Env.hctx (Γ.kill Alpha) Ω).live := fun x => by
        simp only [Env.hctx_live_iff, BC.LftCtx.extend_nil_congr (Γ.kill Alpha) hmem₁]
      obtain ⟨hdir, hc⟩ := hR hlast
      obtain ⟨hmem₂, h₂⟩ := (DirectReorgEnd.hiddenEndStep hK hdir).hiddenWfEnd h₁ (hc _ hK)
      exact ⟨fun a => (hmem₂ a).trans (hmem₁ a), h₂⟩

/-- `Env.HiddenWfEnd.reorgEnd_selfref_hctx` for one step. -/
theorem Env.HiddenWfEnd.directReorgEnd_selfref_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hstep : DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω')
    (hc : Env.ContainedStep (Env.hctx (Γ.kill Alpha) Ω) Ω Ω')
    (h : Env.HiddenWfEnd Γ Alpha Ω) :
    (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧ Env.HiddenWfEnd Γ Alpha Ω' :=
  (DirectReorgEnd.hiddenEndStep (fun _ => Iff.rfl) hstep).hiddenWfEnd h hc

/-! ### BC endability across `Env.hctx`

`BC.Ty.Endable.extend_nil_of_not_mem`, `BC.Ty.Endable.of_leExcept` and
`BC.Ctx.LeExcept.extend_nil_self` are context-generic (moved here from `Preservation/PreserveHard`). -/

/-- BC endability in `Γ` holds in `Γ ∪ {X, ∅}` for a type that does not mention a lifetime of
    `X`: a lifetime dead in `Γ ∪ {X, ∅}` is dead in `Γ`, and the subtyping and forgettability
    premises transfer (`BC.Subtype.extend_nil_of_not_mem`,
    `BC.Forgettable.extend_nil_of_not_mem`). -/
theorem BC.Ty.Endable.extend_nil_of_not_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} (hD : D.WellFormed) {τ : BC.Ty}
    (h : τ.Endable D Δ.toBC Γ) :
    (∀ x ∈ X, x ∉ τ.lifetimes) → τ.WellFormedL D Δ.toBC → τ.Closed →
      τ.Endable D Δ.toBC (Γ.extend X []) := by
  induction h with
  | lit hv => exact fun _ _ _ => .lit hv
  | var hv => exact fun _ _ _ => .var hv
  | tuple hv _ ih =>
      intro hX hw hc
      subst hv
      refine .tuple rfl fun i hi => ih i hi (fun x hx hm => hX x hx ?_)
        ((BC.Ty.WellFormedL.tuple_iff.mp hw) _ (List.getElem_mem hi)) (by lcv_close)
      simp only [BC.Ty.lifetimes]
      exact BC.Tys.lifetimes_subset_foldl (List.getElem_mem hi) hm
  | mutBorrow hv hd _ ih =>
      intro hX hw hc
      subst hv
      have hw' := BC.Ty.WellFormedL.mutBorrow_iff.mp hw
      refine .mutBorrow rfl (fun hd' => BC.Subtype.extend_nil_of_not_mem hD
        (fun x hx hm => hX x hx (by simp [BC.Ty.lifetimes, hm]))
        (fun x hx hm => hX x hx (by simp [BC.Ty.lifetimes, hm])) hw'.2.2 (by lcv_close)
        (by lcv_close) (hd (BC.LftDead.of_extend_nil hd')))
        (ih (fun x hx hm => hX x hx (by simp [BC.Ty.lifetimes, hm])) hw'.2.2 (by lcv_close))
  | shrBorrow hv => exact fun _ _ _ => .shrBorrow hv
  | mutLoan hv _ ih =>
      intro hX hw hc
      subst hv
      exact .mutLoan rfl (ih (fun x hx hm => hX x hx (by simp [BC.Ty.lifetimes, hm]))
        (BC.Ty.WellFormedL.mutLoan_iff.mp hw) (by lcv_close))
  | shrLoan hv _ ih =>
      intro hX hw hc
      subst hv
      exact .shrLoan rfl (ih (fun x hx hm => hX x hx (by simp [BC.Ty.lifetimes, hm]))
        (BC.Ty.WellFormedL.shrLoan_iff.mp hw) (by lcv_close))
  | resBorrow hv _ hd ih =>
      intro hX hw hc
      subst hv
      have hw' := BC.Ty.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl (ih (fun x hx hm => hX x hx (by simp [BC.Ty.lifetimes, hm]))
          hw'.2.1 (by lcv_close))
        (fun hd' => BC.Subtype.extend_nil_of_not_mem hD
          (fun x hx hm => hX x hx (by simp [BC.Ty.lifetimes, hm]))
          (fun x hx hm => hX x hx (by simp [BC.Ty.lifetimes, hm])) hw'.2.1 (by lcv_close)
          (by lcv_close) (hd (BC.LftDead.of_extend_nil hd')))
  | resLoan hv _ _ hd ihc ihf =>
      intro hX hw hc
      subst hv
      have hw' := BC.Ty.WellFormedL.resLoan_iff.mp hw
      refine .resLoan rfl (ihc (fun x hx hm => hX x hx (by simp [BC.Ty.lifetimes, hm]))
          hw'.2.2.2.1 (by lcv_close))
        (ihf (fun x hx hm => hX x hx (by simp [BC.Ty.lifetimes, hm])) hw'.2.2.2.2
          (by lcv_close))
        (fun hd' => BC.Subtype.extend_nil_of_not_mem hD ?_ ?_
          (BC.Ty.WellFormedL.mutBorrow_iff.mpr ⟨hw'.1, hw'.2.2.1, hw'.2.2.2.1⟩)
          (by lcv_close) (by lcv_close) (hd (BC.LftDead.of_extend_nil hd')))
      · intro x hx hm
        refine hX x hx ?_
        simp only [BC.Ty.lifetimes, Finset.mem_union] at hm ⊢
        exact Or.inl (Or.inl hm)
      · intro x hx hm
        refine hX x hx ?_
        simp [BC.Ty.lifetimes] at hm
  | box hv _ ih =>
      intro hX hw hc
      subst hv
      exact .box rfl (ih (fun x hx hm => hX x hx (by simpa [BC.Ty.lifetimes] using hm))
        (BC.Ty.WellFormedL.box_iff.mp hw) (by lcv_close))
  | bot hv => exact fun _ _ _ => .bot hv
  | fnPtr hv => exact fun _ _ _ => .fnPtr hv
  | @adtPending v T T_d αs τs hv hd hp hf =>
      intro hX hw hc
      subst hv
      obtain ⟨i, hi, hdi⟩ := hp
      refine .adtPending rfl hd ⟨i, hi, BC.LftDead.extend_nil_of_not_mem hdi fun a ha hx => ?_⟩
        (BC.Forgettable.extend_nil_of_not_mem hD hX hw hc hf)
      refine hX a hx ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
        List.mem_map]
      refine Or.inl ⟨_, ⟨αs[i], List.getElem_mem hi, rfl⟩, ?_⟩
      simp [ha, BC.LftVar.ofOpt, BC.LftVar.toFree?]
  | adt hv hd hnp _ ih =>
      intro hX hw hc
      subst hv
      refine .adt rfl hd (fun ⟨i, hi, hdi⟩ => hnp ⟨i, hi, BC.LftDead.of_extend_nil hdi⟩)
        fun j hj hf => ih j hj hf (fun x hx hm => hX x hx ?_)
          ((BC.Ty.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj)) (by lcv_close)
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact Or.inr (BC.Tys.lifetimes_subset_foldl (List.getElem_mem hj) hm)
  | cons hv _ ih =>
      intro hX hw hc
      subst hv
      refine .cons rfl fun k hk => ih k hk (fun x hx hm => hX x hx ?_) ?_ (by lcv_close)
      · simp only [BC.Ty.lifetimes]
        exact BC.Tys.lifetimes_subset_foldl (List.getElem_mem hk) hm
      · exact (BC.Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)
  | symbolic hv => exact fun _ _ _ => .symbolic hv
  | ifThenElse hv _ _ ih₀ ih₁ =>
      intro hX hw hc
      subst hv
      have hw' := BC.Ty.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl
        (ih₀ (fun x hx hm => hX x hx (by simp [BC.Ty.lifetimes, hm])) hw'.2.1 (by lcv_close))
        (ih₁ (fun x hx hm => hX x hx (by simp [BC.Ty.lifetimes, hm])) hw'.2.2 (by lcv_close))
  | variants hv _ ih =>
      intro hX hw hc
      subst hv
      refine .variants rfl fun n υs hn k hk => ih n υs hn k hk (fun x hx hm => hX x hx
          (BC.Ty.mem_lifetimes_variants.mpr ⟨υs, BC.Variants.lookup_mem hn, _,
            List.getElem_mem hk, hm⟩))
        ((BC.Ty.WellFormedL.variants_iff.mp hw).2.2 υs (BC.Variants.lookup_mem hn) _
          (List.getElem_mem hk))
        (hc.variants_field hn hk)

/-- BC endability moves to a context `Γ'` above `Γ` whose dead lifetimes, except those of `Z`, are
    dead in `Γ`. -/
theorem BC.Ty.Endable.of_le_dead {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Z : Finset Lifetime} (h₁ : BC.Ctx.Le Γ Γ')
    (h₂ : ∀ {a : Option Lifetime}, BC.LftDead Γ' a → BC.LftAvoids Z a → BC.LftDead Γ a)
    {τ : BC.Ty}
    (h : τ.Endable D Δ Γ) : (∀ z ∈ Z, z ∉ τ.lifetimes) → τ.Endable D Δ Γ' := by
  induction h with
  | lit hv => exact fun _ => .lit hv
  | var hv => exact fun _ => .var hv
  | tuple hv _ ih =>
      intro hz
      subst hv
      exact .tuple rfl fun i hi => ih i hi fun z hzZ hzi => hz z hzZ (by
        simp only [BC.Ty.lifetimes]
        exact BC.Tys.lifetimes_subset_foldl (List.getElem_mem hi) hzi)
  | @mutBorrow v α τ_p τ_c hv hd _ ih =>
      intro hz
      subst hv
      simp only [BC.Ty.lifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.freeLifetimes_ofOpt] at hz
      refine .mutBorrow rfl (fun hd' => (hd (h₂ hd'
        fun z hzZ he => hz z hzZ (by simp [he]))).mono h₁)
        (ih fun z hzZ hm => hz z hzZ (by simp [hm]))
  | shrBorrow hv => exact fun _ => .shrBorrow hv
  | mutLoan hv _ ih =>
      intro hz
      subst hv
      exact .mutLoan rfl (ih fun z hzZ hm => hz z hzZ (by simp [BC.Ty.lifetimes, hm]))
  | shrLoan hv _ ih =>
      intro hz
      subst hv
      exact .shrLoan rfl (ih fun z hzZ hm => hz z hzZ (by simp [BC.Ty.lifetimes, hm]))
  | @resBorrow v α β τ_p τ_f hv _ hd ih =>
      intro hz
      subst hv
      simp only [BC.Ty.lifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.freeLifetimes_ofOpt] at hz
      refine .resBorrow rfl (ih fun z hzZ hm => hz z hzZ (by simp [hm]))
        (fun hd' => (hd (h₂ hd' fun z hzZ he => hz z hzZ (by simp [he]))).mono h₁)
  | @resLoan v α β τ_p τ_c τ_f hv _ _ hd ihc ihf =>
      intro hz
      subst hv
      simp only [BC.Ty.lifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.freeLifetimes_ofOpt] at hz
      refine .resLoan rfl (ihc fun z hzZ hm => hz z hzZ (by simp [hm]))
        (ihf fun z hzZ hm => hz z hzZ (by simp [hm]))
        (fun hd' => (hd (h₂ hd' fun z hzZ he => hz z hzZ (by simp [he]))).mono h₁)
  | box hv _ ih =>
      intro hz
      subst hv
      exact .box rfl (ih fun z hzZ hm => hz z hzZ (by simpa [BC.Ty.lifetimes] using hm))
  | bot hv => exact fun _ => .bot hv
  | fnPtr hv => exact fun _ => .fnPtr hv
  | adtPending hv hd hp hf =>
      intro _
      obtain ⟨i, hi, hdi⟩ := hp
      exact .adtPending hv hd ⟨i, hi, h₁.lftDead hdi⟩ (hf.mono h₁)
  | @adt v T T_d αs τs hv hd hnp _ ih =>
      intro hz
      subst hv
      refine .adt rfl hd (fun ⟨i, hi, hdi⟩ => hnp ⟨i, hi, h₂ hdi ?_⟩) fun j hj hf =>
        ih j hj hf fun z hzZ hm => hz z hzZ (by
          simp only [BC.Ty.lifetimes, Finset.mem_union]
          exact Or.inr (BC.Tys.lifetimes_subset_foldl (List.getElem_mem hj) hm))
      intro z hzZ hzi
      apply hz z hzZ
      simp only [BC.Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
        List.mem_map]
      refine Or.inl ⟨_, ⟨αs[i], List.getElem_mem hi, rfl⟩, ?_⟩
      rw [BC.LftVar.toFree?_ofOpt, hzi]
      simp
  | cons hv _ ih =>
      intro hz
      subst hv
      exact .cons rfl fun k hk => ih k hk fun z hzZ hm => hz z hzZ (by
        simp only [BC.Ty.lifetimes]
        exact BC.Tys.lifetimes_subset_foldl (List.getElem_mem hk) hm)
  | symbolic hv => exact fun _ => .symbolic hv
  | ifThenElse hv _ _ ih₀ ih₁ =>
      intro hz
      subst hv
      exact .ifThenElse rfl (ih₀ fun z hzZ hm => hz z hzZ (by simp [BC.Ty.lifetimes, hm]))
        (ih₁ fun z hzZ hm => hz z hzZ (by simp [BC.Ty.lifetimes, hm]))
  | variants hv _ ih =>
      intro hz
      subst hv
      exact .variants rfl fun n υs hn k hk => ih n υs hn k hk fun z hzZ hm => hz z hzZ
        (BC.Ty.mem_lifetimes_variants.mpr ⟨υs, BC.Variants.lookup_mem hn, _,
          List.getElem_mem hk, hm⟩)

/-- BC endability moves to a context `Γ'` above `Γ` that kills no lifetime of the type except
    those of `Z`. -/
theorem BC.Ty.Endable.of_leExcept {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Z : Finset Lifetime} (h₁ : BC.Ctx.Le Γ Γ') (h₂ : BC.Ctx.LeExcept Z Γ' Γ) {τ : BC.Ty}
    (h : τ.Endable D Δ Γ) : (∀ z ∈ Z, z ∉ τ.lifetimes) → τ.Endable D Δ Γ' :=
  BC.Ty.Endable.of_le_dead h₁ (fun hd ha => h₂.lftDead hd ha) h

/-- `Γ ∪ {X, ∅}` weakens `Γ` except on `X`. -/
theorem BC.Ctx.LeExcept.extend_nil_self (K : BC.LftCtx) (X : List Lifetime) :
    BC.Ctx.LeExcept X.toFinset K (K.extend X []) :=
  ⟨fun _ hc => BC.LftLe.assum (BC.LftCtx.mem_extend_nil_constraints.mpr hc),
    fun x hx hn => BC.LftDead.dead rfl fun hl => by
      rcases (BC.LftCtx.extend_nil_live K X x).1 hl with h | h
      · exact hn h
      · exact hx (List.mem_toFinset.mpr h)⟩

/-- BC endability in `Γ` holds in `Γ^Ω` for a type that does not mention a hidden lifetime of `Ω`:
    it holds in `Γ ∪ {hidden(Ω), ∅}`, which `Γ^Ω` weakens with the same dead lifetimes. -/
theorem BC.Ty.Endable.hctx_of_not_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hD : D.WellFormed) {τ : BC.Ty} (h : τ.Endable D Δ.toBC Γ)
    (hX : ∀ x ∈ Ω.hidden, x ∉ τ.lifetimes) (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed) :
    τ.Endable D Δ.toBC (Env.hctx Γ Ω) :=
  BC.Ty.Endable.of_le_dead (Z := ∅) (Env.extend_le_hctx Γ Ω)
    (fun hd _ => BC.LftDead.hctx_iff.mp hd)
    (BC.Ty.Endable.extend_nil_of_not_mem hD h hX hw hc) (fun _ hz => absurd hz (by simp))

/-! ### `var_frozen` readers (body-independent forms of the `.var` frozenness facts) -/

/-- The End-phase `var_frozen`, read in the phase's well-formedness context (twin: `Env.hctx_frozen`;
    `kill(Γ, Α)` keeps the frozen lifetimes, `Env.hctx` adds some). -/
theorem Env.ReorgInvariant.varFrozen_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {Ω : Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    Env.VarPayloadsFrozen (Env.hctx (Γ.kill Alpha) Ω) Ω :=
  hinv.varFrozen.mono (hinv.group.killSet_frozen.symm.subset.trans (Env.frozen_subset_hctx _ Ω))

/-- `var_frozen` from its `EnvRead` form. -/
theorem Env.VarPayloadsFrozen.of_envRead {Γ : LftCtx} {Ω : Env}
    (h : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.Frozen Γ) :
    Env.VarPayloadsFrozen Γ Ω := fun b hb _ _ _ hr => by
  obtain ⟨i, hi⟩ := Env.envRead_of_mem_bindings hb hr
  exact h hi

/-- `var_frozen` in its `EnvRead` form. -/
theorem Env.VarPayloadsFrozen.envRead {Γ : LftCtx} {Ω : Env} (hvf : Env.VarPayloadsFrozen Γ Ω)
    {π : Path} {name : String} {payload : Value} (hr : EnvRead Ω π (.var name payload)) :
    payload.Frozen Γ := by
  cases hr with
  | base hl hrd =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact hvf _ hb hrd

/-- `Γ^Ω` and `thaw(Γ)^Ω` have the same live lifetimes and constraints (the anchor constraints read only `Γ.live`). -/
theorem Env.hctx_le_thaw (Γ : LftCtx) (Ω : Env) :
    BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ.thaw Ω) :=
  ⟨fun _ hc => .assum hc, fun _ hx => .dead rfl hx⟩

/-- The converse of `Env.hctx_le_thaw`. -/
theorem Env.hctx_thaw_le (Γ : LftCtx) (Ω : Env) :
    BC.Ctx.Le (Env.hctx Γ.thaw Ω) (Env.hctx Γ Ω) :=
  ⟨fun _ hc => .assum hc, fun _ hx => .dead rfl hx⟩

/-- `BC.Access.extend_nil` in `Env.hctx Γ Ω`: an access in `Γ` whose source type avoids the hidden
    lifetimes is an access in `Env.hctx Γ Ω` (twin: the same induction — an access reads only the
    liveness of its lifetimes and the constraints of the context, and `Γ^Ω` keeps `Γ`'s constraints
    and adds only the hidden lifetimes to its live set). Body-independent: `BC.Access.hctx`. -/
theorem BC.Access.hctx_of {Γ : LftCtx} {Ω : Env} {σ τ : BC.Ty}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems} (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (h : BC.Ty.PlaceProj Γ σ P k τ Pi) (hσ : ∀ x ∈ Ω.hidden, x ∉ σ.lifetimes)
    (hk : ∀ β, k = .deref β → β ∉ Ω.hidden) :
    BC.Ty.PlaceProj (Env.hctx Γ Ω) σ P k τ Pi :=
  BC.Access.hctx hX h hσ hk

/-- A lifetime dead in `Env.hctx Ξ Ω` is dead in `Ξ` (the live set only grows). -/
theorem BC.LftDead.of_hctx {Ξ : LftCtx} {Ω : Env} {α : Option Lifetime}
    (hd : BC.LftDead (Env.hctx Ξ Ω) α) : BC.LftDead Ξ α := by
  cases hd with
  | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  | dead hdeq hn => cases hdeq; exact .dead rfl fun hl => hn ((Env.hctx_live_mem_iff _ _ _).2 (.inl hl))

end BorrowCheck.LLBCA

end

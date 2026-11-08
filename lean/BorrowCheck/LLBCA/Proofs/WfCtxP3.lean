module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PairingTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access

/-!
# More facts on the context `Env.wfCtx Γ Ω` (end phase, calls)

Proof-only companion of `BorrowCheck.LLBCA.Proofs.WfCtx`. Each lemma also holds of the hidden
extension `Γ^Ω` (`Env.hctx`); its docstring names that twin. The proofs read the body
`Γ ∪ {hidden(Ω), ∅}` through `Env.wfCtx_eq_extend`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- **I6** for an environment with the same `Γ^Ω`: the context of a later environment of the
    same phase, over the context of the first, is the context of the first (twin:
    `Env.hctx_congr`-transport and `Env.hctx_idem`). -/
theorem Env.wfCtx_wfCtx_of_hctx_eq (Γ : LftCtx) {Ω₀ Ω : Env}
    (h : Env.hctx (Env.wfCtx Γ Ω₀) Ω = Env.hctx (Env.wfCtx Γ Ω₀) Ω₀) :
    Env.wfCtx (Env.wfCtx Γ Ω₀) Ω = Env.wfCtx Γ Ω₀ :=
  (Env.wfCtx_congr h).trans (Env.wfCtx_idem Γ Ω₀)

/-- **I8** (same environment). `Env.wfCtx` is monotone in the context, when the hidden lifetimes
    are live in neither (twin: `Env.hctx_le` with `BC.Ctx.Le.extend_nil_mono` and the anchor pairs
    kept). -/
theorem Env.wfCtx_le_mono {Γ Γ' : LftCtx} {Ω : Env} (h : BC.Ctx.Le Γ Γ')
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hX' : ∀ x ∈ Ω.hidden, x ∉ Γ'.live) :
    BC.Ctx.Le (Env.wfCtx Γ Ω) (Env.wfCtx Γ' Ω) := by
  rw [Env.wfCtx_eq_extend, Env.wfCtx_eq_extend]
  exact BC.Ctx.Le.extend_nil_mono h hX hX'

/-- A context equal to its `Env.wfCtx` derives the constraints of the latter
    (body-independent). -/
theorem Env.wfCtx_le_of_eq {Γ : LftCtx} {Ω : Env} (h : Env.wfCtx Γ Ω = Γ) :
    BC.Ctx.Le (Env.wfCtx Γ Ω) Γ := by
  rw [h]
  exact BC.Ctx.Le.refl _

/-- A context equal to its `Env.wfCtx` has the hidden lifetimes live (body-independent). -/
theorem Env.live_of_wfCtx_eq {Γ : LftCtx} {Ω : Env} (h : Env.wfCtx Γ Ω = Γ) {x : Lifetime}
    (hx : x ∈ Ω.hidden) : x ∈ Γ.live := by
  have hl := (Env.wfCtx_live_iff Γ Ω x).2 (Or.inr hx)
  rwa [h] at hl

/-- `pinned_links` of a later environment of the phase, from `Env.PinnedLinksAt` in the context of the
    first (body-independent). -/
theorem Env.PinnedLinksAt.toPinnedLinks_of_wfCtx_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.PinnedLinksAt D Δ (Env.wfCtx Γ Ω) Ω')
    (hW : Env.wfCtx Γ Ω' = Env.wfCtx Γ Ω) : Env.PinnedLinks D Δ Γ Ω' := by
  rw [← hW] at h
  exact h.toPinnedLinks_wfCtx

/-- The hidden lifetimes of a binding of `Ω` are live in `Env.wfCtx Γ Ω` (twin: `Env.hctx_live`;
    `Env.wfCtx` form of `EnvRead.hiddenLive`). -/
theorem EnvRead.hiddenLive_wfCtx {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (Γ : LftCtx) : v.HiddenLive (Env.wfCtx Γ Ω) :=
  fun η hη => (Env.wfCtx_live_iff Γ Ω η).2 (Or.inr (h.hidden_subset η hη))

/-- **I7 (equality form).** Killing the non-hidden lifetimes of `Α` in `Env.wfCtx Γ Ω` is the
    context of `kill(Γ, Α)`, when the hidden lifetimes are not live in `Γ` and no frozen
    lifetime of `Γ` dies (twin: `Env.hctx` — the anchor pairs end at hidden lifetimes, which no
    kill reaches, and `frz` is unchanged because every frozen lifetime survives). -/
theorem Env.wfCtx_killSet_filter {Γ : LftCtx} {Ω : Env} {Alpha : Finset Lifetime}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) : BC.NoOutliveFrozen Γ Alpha →
    (Env.wfCtx Γ Ω).killSet (Alpha.filter (· ∉ Ω.hidden)) = Env.wfCtx (Γ.killSet Alpha) Ω :=
  fun _ => by
    rw [Env.wfCtx_eq_extend, Env.wfCtx_eq_extend,
      BC.LftCtx.killSet_extend_nil hX (fun a ha => (Finset.mem_filter.mp ha).2),
      BC.LftCtx.killSet_filter_not_mem hX]

/-- `noLifetimeFor` only reads the live lifetimes (twin: `Iff.rfl`). -/
theorem Value.noLifetimeFor.hctx_iff_wfCtx {Γ : LftCtx} {Ω : Env} {v : Value} :
    v.noLifetimeFor (Env.hctx Γ Ω) ↔ v.noLifetimeFor (Env.wfCtx Γ Ω) := by
  rw [Env.wfCtx_eq_extend]
  exact Value.noLifetimeFor.hctx_iff

/-- The closing `jend`, its value-level transports read in `Env.wfCtx Γ Ω` (twin: the
    definition of `Env.EndLifetimes`). -/
theorem Env.EndLifetimes.iff_wfCtx {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω' : Env} :
    Env.EndLifetimes D Γ Ω Ω' ↔ Ω.frames = Ω'.frames ∧
      List.Forall₂ (fun p p' => p.1 = p'.1 ∧
        Value.EndLifetimes D (Env.wfCtx Γ Ω) p.2 p'.2) Ω.bindings Ω'.bindings := by
  rw [Env.wfCtx_eq_extend]
  exact Env.EndLifetimes.iff_extend

/-- `AnchorsDead` only reads the dead lifetimes (twin: `Iff.rfl`). -/
theorem Value.AnchorsDead.hctx_iff_wfCtx {Γ : LftCtx} {Ω : Env} {v : Value} :
    v.AnchorsDead (Env.hctx Γ Ω) ↔ v.AnchorsDead (Env.wfCtx Γ Ω) := by
  rw [Env.wfCtx_eq_extend]
  exact Value.AnchorsDead.hctx_iff

/-- The type-variable context stays well formed in `Env.wfCtx Γ Ω` (twin: `Γ^Ω` has more frozen
    lifetimes and the constraints of `Γ`; the forgetting of a concretization, whose lifetimes are
    frozen in `Γ`, transfers by `BC.Forgettable.keep` with `F = Γ.frozen`). -/
theorem TyVarCtx.WellFormed.wfCtx_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (h : TyVarCtx.WellFormed D Δ Γ) :
    TyVarCtx.WellFormed D Δ (Env.wfCtx Γ Ω) := by
  rw [Env.wfCtx_eq_extend]
  exact (TyVarCtx.WellFormed.extend_nil_iff hX).mpr h

/-- `Env.HiddenWfEnd.reorgEnd_selfref` for runtime steps deciding deadness in
    `Env.wfCtx (kill(Γ, Α)) Ω` (twin: its proof only reads the live lifetimes of the step context,
    those of `kill(Γ, Α)^Ω`). -/
theorem Env.HiddenWfEnd.reorgEnd_selfref_wfCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hstep : ReorgEnd D Δ (Env.wfCtx (Γ.killSet Alpha) Ω) Ω Ω')
    (h : Env.HiddenWfEnd Γ Alpha Ω) :
    (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧ Env.HiddenWfEnd Γ Alpha Ω' := by
  rw [Env.wfCtx_eq_extend] at hstep
  exact Env.HiddenWfEnd.reorgEnd_selfref hstep h

/-! ### BC endability across `Env.wfCtx`

`BC.Value.Endable.extend_nil_of_not_mem`, `BC.Value.Endable.of_leExcept` and
`BC.Ctx.LeExcept.extend_nil_self` are context-generic (moved here from `Preservation/PreserveHard`). -/

/-- BC endability in `Γ` holds in `Γ ∪ {X, ∅}` for a type that does not mention a lifetime of
    `X`: a lifetime dead in `Γ ∪ {X, ∅}` is dead in `Γ`, and the subtyping and forgettability
    premises transfer (`BC.Subtype.extend_nil_of_not_mem`,
    `BC.Forgettable.extend_nil_of_not_mem`). -/
theorem BC.Value.Endable.extend_nil_of_not_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {X : List Lifetime} (hD : D.WellFormed) {τ : BC.Value}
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
        ((BC.Value.WellFormedL.tuple_iff.mp hw) _ (List.getElem_mem hi)) (by lcv_close)
      simp only [BC.Value.lifetimes]
      exact BC.Values.lifetimes_subset_foldl (List.getElem_mem hi) hm
  | mutBorrow hv hd _ ih =>
      intro hX hw hc
      subst hv
      have hw' := BC.Value.WellFormedL.mutBorrow_iff.mp hw
      refine .mutBorrow rfl (fun hd' => BC.Subtype.extend_nil_of_not_mem hD
        (fun x hx hm => hX x hx (by simp [BC.Value.lifetimes, hm]))
        (fun x hx hm => hX x hx (by simp [BC.Value.lifetimes, hm])) hw'.2.2 (by lcv_close)
        (by lcv_close) (hd (BC.LftDead.of_extend_nil hd')))
        (ih (fun x hx hm => hX x hx (by simp [BC.Value.lifetimes, hm])) hw'.2.2 (by lcv_close))
  | shrBorrow hv => exact fun _ _ _ => .shrBorrow hv
  | mutLoan hv _ ih =>
      intro hX hw hc
      subst hv
      exact .mutLoan rfl (ih (fun x hx hm => hX x hx (by simp [BC.Value.lifetimes, hm]))
        (BC.Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close))
  | shrLoan hv _ ih =>
      intro hX hw hc
      subst hv
      exact .shrLoan rfl (ih (fun x hx hm => hX x hx (by simp [BC.Value.lifetimes, hm]))
        (BC.Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close))
  | resBorrow hv _ hd ih =>
      intro hX hw hc
      subst hv
      have hw' := BC.Value.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl (ih (fun x hx hm => hX x hx (by simp [BC.Value.lifetimes, hm]))
          hw'.2.1 (by lcv_close))
        (fun hd' => BC.Subtype.extend_nil_of_not_mem hD
          (fun x hx hm => hX x hx (by simp [BC.Value.lifetimes, hm]))
          (fun x hx hm => hX x hx (by simp [BC.Value.lifetimes, hm])) hw'.2.1 (by lcv_close)
          (by lcv_close) (hd (BC.LftDead.of_extend_nil hd')))
  | resLoan hv _ _ hd ihc ihf =>
      intro hX hw hc
      subst hv
      have hw' := BC.Value.WellFormedL.resLoan_iff.mp hw
      refine .resLoan rfl (ihc (fun x hx hm => hX x hx (by simp [BC.Value.lifetimes, hm]))
          hw'.2.2.2.1 (by lcv_close))
        (ihf (fun x hx hm => hX x hx (by simp [BC.Value.lifetimes, hm])) hw'.2.2.2.2
          (by lcv_close))
        (fun hd' => BC.Subtype.extend_nil_of_not_mem hD ?_ ?_
          (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hw'.1, hw'.2.2.1, hw'.2.2.2.1⟩)
          (by lcv_close) (by lcv_close) (hd (BC.LftDead.of_extend_nil hd')))
      · intro x hx hm
        refine hX x hx ?_
        simp only [BC.Value.lifetimes, Finset.mem_union] at hm ⊢
        exact Or.inl (Or.inl hm)
      · intro x hx hm
        refine hX x hx ?_
        simp [BC.Value.lifetimes] at hm
  | box hv _ ih =>
      intro hX hw hc
      subst hv
      exact .box rfl (ih (fun x hx hm => hX x hx (by simpa [BC.Value.lifetimes] using hm))
        (BC.Value.WellFormedL.box_iff.mp hw) (by lcv_close))
  | bot hv => exact fun _ _ _ => .bot hv
  | fnPtr hv => exact fun _ _ _ => .fnPtr hv
  | @adtPending v T T_d αs τs hv hd hp hf =>
      intro hX hw hc
      subst hv
      obtain ⟨i, hi, hdi⟩ := hp
      refine .adtPending rfl hd ⟨i, hi, BC.LftDead.extend_nil_of_not_mem hdi fun a ha hx => ?_⟩
        (BC.Forgettable.extend_nil_of_not_mem hD hX hw hc hf)
      refine hX a hx ?_
      simp only [BC.Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
        List.mem_map]
      refine Or.inl ⟨_, ⟨αs[i], List.getElem_mem hi, rfl⟩, ?_⟩
      simp [ha, BC.LftVar.ofOpt, BC.LftVar.toFree?]
  | adt hv hd hnp _ ih =>
      intro hX hw hc
      subst hv
      refine .adt rfl hd (fun ⟨i, hi, hdi⟩ => hnp ⟨i, hi, BC.LftDead.of_extend_nil hdi⟩)
        fun j hj hf => ih j hj hf (fun x hx hm => hX x hx ?_)
          ((BC.Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj)) (by lcv_close)
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr (BC.Values.lifetimes_subset_foldl (List.getElem_mem hj) hm)
  | cons hv _ ih =>
      intro hX hw hc
      subst hv
      refine .cons rfl fun k hk => ih k hk (fun x hx hm => hX x hx ?_) ?_ (by lcv_close)
      · simp only [BC.Value.lifetimes]
        exact BC.Values.lifetimes_subset_foldl (List.getElem_mem hk) hm
      · exact (BC.Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)
  | symbolic hv => exact fun _ _ _ => .symbolic hv
  | ifThenElse hv _ _ ih₀ ih₁ =>
      intro hX hw hc
      subst hv
      have hw' := BC.Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl
        (ih₀ (fun x hx hm => hX x hx (by simp [BC.Value.lifetimes, hm])) hw'.2.1 (by lcv_close))
        (ih₁ (fun x hx hm => hX x hx (by simp [BC.Value.lifetimes, hm])) hw'.2.2 (by lcv_close))

/-- BC endability moves to a context `Γ'` above `Γ` that kills no lifetime of the type except
    those of `Z`. -/
theorem BC.Value.Endable.of_leExcept {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Z : Finset Lifetime} (h₁ : BC.Ctx.Le Γ Γ') (h₂ : BC.Ctx.LeExcept Z Γ' Γ) {τ : BC.Value}
    (h : τ.Endable D Δ Γ) : (∀ z ∈ Z, z ∉ τ.lifetimes) → τ.Endable D Δ Γ' := by
  induction h with
  | lit hv => exact fun _ => .lit hv
  | var hv => exact fun _ => .var hv
  | tuple hv _ ih =>
      intro hz
      subst hv
      exact .tuple rfl fun i hi => ih i hi fun z hzZ hzi => hz z hzZ (by
        simp only [BC.Value.lifetimes]
        exact BC.Values.lifetimes_subset_foldl (List.getElem_mem hi) hzi)
  | @mutBorrow v α τ_p τ_c hv hd _ ih =>
      intro hz
      subst hv
      simp only [BC.Value.lifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.freeLifetimes_ofOpt] at hz
      refine .mutBorrow rfl (fun hd' => (hd (h₂.lftDead hd'
        fun z hzZ he => hz z hzZ (by simp [he]))).mono h₁)
        (ih fun z hzZ hm => hz z hzZ (by simp [hm]))
  | shrBorrow hv => exact fun _ => .shrBorrow hv
  | mutLoan hv _ ih =>
      intro hz
      subst hv
      exact .mutLoan rfl (ih fun z hzZ hm => hz z hzZ (by simp [BC.Value.lifetimes, hm]))
  | shrLoan hv _ ih =>
      intro hz
      subst hv
      exact .shrLoan rfl (ih fun z hzZ hm => hz z hzZ (by simp [BC.Value.lifetimes, hm]))
  | @resBorrow v α β τ_p τ_f hv _ hd ih =>
      intro hz
      subst hv
      simp only [BC.Value.lifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.freeLifetimes_ofOpt] at hz
      refine .resBorrow rfl (ih fun z hzZ hm => hz z hzZ (by simp [hm]))
        (fun hd' => (hd (h₂.lftDead hd' fun z hzZ he => hz z hzZ (by simp [he]))).mono h₁)
  | @resLoan v α β τ_p τ_c τ_f hv _ _ hd ihc ihf =>
      intro hz
      subst hv
      simp only [BC.Value.lifetimes, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.freeLifetimes_ofOpt] at hz
      refine .resLoan rfl (ihc fun z hzZ hm => hz z hzZ (by simp [hm]))
        (ihf fun z hzZ hm => hz z hzZ (by simp [hm]))
        (fun hd' => (hd (h₂.lftDead hd' fun z hzZ he => hz z hzZ (by simp [he]))).mono h₁)
  | box hv _ ih =>
      intro hz
      subst hv
      exact .box rfl (ih fun z hzZ hm => hz z hzZ (by simpa [BC.Value.lifetimes] using hm))
  | bot hv => exact fun _ => .bot hv
  | fnPtr hv => exact fun _ => .fnPtr hv
  | adtPending hv hd hp hf =>
      intro _
      obtain ⟨i, hi, hdi⟩ := hp
      exact .adtPending hv hd ⟨i, hi, h₁.lftDead hdi⟩ (hf.mono h₁)
  | @adt v T T_d αs τs hv hd hnp _ ih =>
      intro hz
      subst hv
      refine .adt rfl hd (fun ⟨i, hi, hdi⟩ => hnp ⟨i, hi, h₂.lftDead hdi ?_⟩) fun j hj hf =>
        ih j hj hf fun z hzZ hm => hz z hzZ (by
          simp only [BC.Value.lifetimes, Finset.mem_union]
          exact Or.inr (BC.Values.lifetimes_subset_foldl (List.getElem_mem hj) hm))
      intro z hzZ hzi
      apply hz z hzZ
      simp only [BC.Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
        List.mem_map]
      refine Or.inl ⟨_, ⟨αs[i], List.getElem_mem hi, rfl⟩, ?_⟩
      rw [BC.LftVar.toFree?_ofOpt, hzi]
      simp
  | cons hv _ ih =>
      intro hz
      subst hv
      exact .cons rfl fun k hk => ih k hk fun z hzZ hm => hz z hzZ (by
        simp only [BC.Value.lifetimes]
        exact BC.Values.lifetimes_subset_foldl (List.getElem_mem hk) hm)
  | symbolic hv => exact fun _ => .symbolic hv
  | ifThenElse hv _ _ ih₀ ih₁ =>
      intro hz
      subst hv
      exact .ifThenElse rfl (ih₀ fun z hzZ hm => hz z hzZ (by simp [BC.Value.lifetimes, hm]))
        (ih₁ fun z hzZ hm => hz z hzZ (by simp [BC.Value.lifetimes, hm]))

/-- `Γ ∪ {X, ∅}` weakens `Γ` except on `X`. -/
theorem BC.Ctx.LeExcept.extend_nil_self (K : BC.LftCtx) (X : List Lifetime) :
    BC.Ctx.LeExcept X.toFinset K (K.extend X []) :=
  ⟨fun _ hc => BC.LftLe.assum (BC.LftCtx.mem_extend_nil_constraints.mpr hc),
    fun x hx hn => BC.LftDead.mem fun hl => by
      rcases (BC.LftCtx.extend_nil_live K X x).1 hl with h | h
      · exact hn h
      · exact hx (List.mem_toFinset.mpr h)⟩

/-- BC endability in `Γ` holds in `Env.wfCtx Γ Ω` for a type that does not mention a hidden lifetime
    of `Ω` (twin: as `BC.Subtype.hctx_of_not_mem`, by `keep` with `F` the lifetimes of the type). -/
theorem BC.Value.Endable.wfCtx_of_not_mem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hD : D.WellFormed) {τ : BC.Value} (h : τ.Endable D Δ.toBC Γ)
    (hX : ∀ x ∈ Ω.hidden, x ∉ τ.lifetimes) (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed) :
    τ.Endable D Δ.toBC (Env.wfCtx Γ Ω) := by
  rw [Env.wfCtx_eq_extend]
  exact BC.Value.Endable.extend_nil_of_not_mem hD h hX hw hc

/-- BC endability in `Env.wfCtx Γ Ω` holds in `Γ` for a type that does not mention a hidden
    lifetime of `Ω` (twin: a constraint of `Γ^Ω` between lifetimes that are not hidden is derivable in
    `Γ` (I10, `Env.hctx_lftLe_reflect`), and the dead lifetimes off `hidden(Ω)` agree; not yet proved). -/
theorem BC.Value.Endable.of_wfCtx_of_not_mem {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {τ : BC.Value} (h : τ.Endable D Δ (Env.wfCtx Γ Ω))
    (hX : ∀ x ∈ Ω.hidden, x ∉ τ.lifetimes) : τ.Endable D Δ Γ := by
  rw [Env.wfCtx_eq_extend] at h
  exact BC.Value.Endable.of_leExcept (BC.Ctx.Le.extend_nil _ _)
    (BC.Ctx.LeExcept.extend_nil_self _ Ω.hidden) h
    (fun z hz hm => hX z (List.mem_toFinset.mp hz) hm)

end BorrowCheck.LLBCA

end

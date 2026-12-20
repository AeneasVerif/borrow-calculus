module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLive

@[expose] public section

/-! # The outer-frame bad-header class (D3) under `outer_mb_syn` (round m364A, round B1)

Port of investigator m353I's `Tests/M353IClassScratch.lean` (`reports/bc3-wI-m353.md` cp. 1, 2,
4, 6; kernel-checked there, re-run by attacker m355C, `reports/bc3-wC-m355.md` cp. 1), with
m355C's corrected slot burial C1 (`Env.OuterSlotSubjBuried_m355C`, `Cleanup/PostWalkKit.lean`;
m353I's `Env.OuterSlotOffSpine_m353I` is FALSE at m355C's crate KRB) in place of m353I's. The
stored clause is `Env.OuterMbSyn_m353I` (field `Env.SimInvariant.outerMbSyn`).

* `Env.OuterSubj_m353I` (the class's subject) and `Env.D3Class_m353I` (the class): m353I's
  definitions verbatim.
* `Env.OuterSubj_m353I.inArl_m353I`: under `outer_mb_syn` and C1 every subject is in activated
  content; `Env.D3Class_m353I.false_m353I`: the class outside activated content is empty.
* `Env.WalkViolator.outerSubj_m353I`, `Env.WalkViolator.outerMbSyn_false_m353I`: an outer exit-walk
  violator is a subject, and none exists outside activated content (uses 1, 2).
* `Env.WalkTrigSubj_m140D.outerSubj_m353I`, `Env.SiteOnTrigger_m140D.outer_false_m353I`: an outer
  walk trigger is a subject; no realized site on a trigger at an outer binding (uses 3, 4; the
  trigger form `Env.WalkTrigSubj_m140D.outer_false_m358C` is in `PostWalkKit.lean`, read by the
  walk's dispatch).
* Row instances: `Env.leafSharedOuter_vacuous_m353I`, `Env.deadRightUngated_outer_vacuous_m353I`,
  `Env.descRes_outer_vacuous_m353I` (their walk-state facts: `outer_mb_syn`, proved at every walk
  state by round m366A, `Env.OuterMbSyn_m353I.walkState_m366A`, and the slot burial, proved at
  every walk state by round m374A, `Env.OuterSlotSubjBuried_m355C.walkState_m374A`; the former row
  `Env.WalkOpen.slotBuried_m366A` is deleted). Not yet read by the rows themselves (round B5).

Proof-only.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The subject of the class** (m353I's `Env.OuterSubj_m353I`, verbatim): a mutable borrow of an
    OUTER named binding on a folded spine, either (S-N) of a non-frozen, non-frozen-reached initial
    lifetime outside every fold hiding its chain (the exit walk's violators, the walk's T1
    subjects), or (S-L) below a landing slot of the End (the walk's T3 subjects). -/
def Env.OuterSubj_m353I (Γ : BC.LftCtx) (Ω₀ Ω : Env) (i : Nat) (W : PathElems) : Prop :=
  Ω.curFrame.bindings.length ≤ i ∧ ∃ (x : String) (root : Value),
    Ω.bindings[i]? = some (.named x, root) ∧ root.FoldedSpineAlong W ∧
    ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read root W (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      ((α₀ ∉ Γ.frozen ∧ α₀ ∉ Env.frz Γ Ω ∧ ¬ root.InsideFoldedHidingChainAlong Ω W α₀) ∨
        ∃ (P S : PathElems) (α₁ : Lifetime), W = P ++ S ∧ Env.LandingSlot Ω₀ Ω i P α₁)

/-- **The outer-frame bad-header class (D3)** (m353I's `Env.D3Class_m353I`, verbatim): a subject at
    `W` below a mutable borrow `Y` crossed in a typed container (`Value.TypeAnchor`) of the same
    outer binding, whose node in the container's type is a BAD header in a context at least as dead
    as `Γ^Ω` where `Y`'s content is typed at its promise. -/
def Env.D3Class_m353I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω₀ Ω : Env) (i : Nat)
    (W : PathElems) : Prop :=
  Env.OuterSubj_m353I Γ Ω₀ Ω i W ∧
  ∃ (x : String) (root : Value) (Qa : PathElems) (c : Value) (τ : BC.Ty) (P₁ S : PathElems)
    (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_0 σ : BC.Ty) (u : Value)
    (b : Option BC.LftVar) (Pt Cc : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) ∧ root.TypeAnchor D Qa c τ ∧
    W = Qa ++ P₁ ++ .deref :: S ∧ Read c P₁ (.mutBorrow ℓ β₀ β σ_0 σ u) ∧
    BC.Ty.StructAt τ (PathElems.toBCS P₁) (.mutBorrow b Pt Cc) ∧
    ∃ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G ∧ HasType D Δ G ∅ u σ ∧
      ¬ BC.Subtype D Δ.toBC G ∅ Cc Pt

/-- **The class leaves activated content only** (m355C's `Env.OuterSubj_m355C.inArl`): under
    `outer_mb_syn` and the slot burial C1, a subject of the class is in activated content. -/
theorem Env.OuterSubj_m353I.inArl_m353I {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat} {W : PathElems}
    (h : Env.OuterSubj_m353I Γ Ω₀ Ω i W) (hB : Env.OuterMbSyn_m353I Γ Ω)
    (hS : Env.OuterSlotSubjBuried_m355C Ω₀ Ω) :
    ∃ (x : String) (root : Value), Ω.bindings[i]? = some (.named x, root) ∧
      root.InArlArbContent W := by
  obtain ⟨hi, x, root, hb, hsp, ℓ, α₀, α, τ_p_0, τ_p, w, hr, hN | ⟨P, S, α₁, rfl, hslot⟩⟩ := h
  · obtain ⟨hfz, hfrz, hnc⟩ := hN
    rcases (hB i x root W ℓ α₀ α τ_p_0 τ_p w hi hb hr).1 hfz hfrz with h₁ | h₁
    · exact absurd hsp h₁
    · exact absurd h₁ hnc
  · rcases hS i P S α₁ x root ℓ α₀ α τ_p_0 τ_p w hslot hb hr with h₁ | h₁
    · exact absurd hsp h₁
    · exact ⟨x, root, hb, h₁⟩

/-- **The class outside activated content is EMPTY** under `outer_mb_syn` and the slot burial. -/
theorem Env.D3Class_m353I.false_m353I {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat} {W : PathElems}
    (h : Env.D3Class_m353I D Δ Γ Ω₀ Ω i W) (hB : Env.OuterMbSyn_m353I Γ Ω)
    (hS : Env.OuterSlotSubjBuried_m355C Ω₀ Ω)
    (hna : ∀ x root, Ω.bindings[i]? = some (.named x, root) → ¬ root.InArlArbContent W) :
    False := by
  obtain ⟨x, root, hb, ha⟩ := h.1.inArl_m353I hB hS
  exact hna x root hb ha

/-- **An outer exit-walk violator is an (S-N) subject** (uses 1, 2: `rnfWrapOther` (iii),
    `descRes`'s outer item): `α₀` is hidden (so not frozen, `hidden_wf`), unprotected (so not
    frozen-reached, `frz ⊆ prot`), and pinnable (so no fold on its path hides its chain). -/
theorem Env.WalkViolator.outerSubj_m353I {Γ : BC.LftCtx} {E S : String → Prop}
    {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hout : Ω.OutsideCurFrame π) (Ω₀ : Env) :
    Env.OuterSubj_m353I Γ Ω₀ Ω π.pos π.projs := by
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  refine ⟨hout, x, root, hv.get, Value.PinAlong.foldedSpine _ hv.pinAlong, ℓ, α₀, some α, τ_p_0,
    τ_p, w, hv.read, .inl ⟨hhw.hidden_not_frozen_m147D α₀ hv.init_hidden,
      fun hf => hv.init_unprot (Env.frz_subset_prot Γ Ω hf), fun hc => ?_⟩⟩
  exact Value.PinnableAlong.not_insideFoldedHidingChain hv.get hv.pinnable
    (Value.InsideFoldedHidingChainAlong.toEnv hv.get hc)

/-- **No outer exit-walk violator** under `outer_mb_syn` at the walk's state (round m402A: V1's
    exemption-free clause; formerly outside activated content only). -/
theorem Env.WalkViolator.outerMbSyn_false_m353I {Γ : BC.LftCtx} {E S : String → Prop}
    {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hout : Ω.OutsideCurFrame π) (hB : Env.OuterMbSyn_m353I Γ Ω) : False := by
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  rcases (hB π.pos x root π.projs ℓ α₀ (some α) τ_p_0 τ_p w hout hv.get hv.read).1
      (hhw.hidden_not_frozen_m147D α₀ hv.init_hidden)
      (fun hf => hv.init_unprot (Env.frz_subset_prot Γ Ω hf)) with h | h
  · exact h (Value.PinAlong.foldedSpine _ hv.pinAlong)
  · exact Value.PinnableAlong.not_insideFoldedHidingChain hv.get hv.pinnable
      (Value.InsideFoldedHidingChainAlong.toEnv hv.get h)

/-- **An outer walk trigger is a subject of the class** (uses 3, 4: `leafSharedOuter_m206C`,
    `deadRightUngated` at an outer binding; round m386B: the first row is deleted and the second
    takes `hcur`, both reads now being current-frame): T1 is (S-N), T3 is (S-L), T2 is
    current-frame. -/
theorem Env.WalkTrigSubj_m140D.outerSubj_m353I {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat}
    {W : PathElems} (h : Env.WalkTrigSubj_m140D D Δ Γ Ω₀ Ω i W)
    (hi : Ω.curFrame.bindings.length ≤ i) (hhw : Env.HiddenWf Γ Ω) :
    Env.OuterSubj_m353I Γ Ω₀ Ω i W := by
  obtain ⟨x, root, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := h.normal
  have hsp : root.FoldedSpineAlong W := h.foldedSpine_m364A hb
  rcases h with ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, -, hc, hch, -, -⟩ |
      ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hr, -, -, hcur, -, -⟩ |
      ⟨P, S', α₁, ℓ, a₀, a, τ_p_0, τ_p, w, β, hW', hslot, hr, -⟩
  · refine ⟨hi, x, root, hb, hsp, ℓ, α₀, α, τ_p_0, τ_p, w, hr.read_of_get_m364A hb,
      .inl ⟨?_, ?_, fun hc' => hch (Value.InsideFoldedHidingChainAlong.toEnv hb hc')⟩⟩
    · rcases hc with hc | ⟨-, hc⟩
      · exact hhw.hidden_not_frozen_m147D α₀ (List.mem_toFinset.mp (Finset.mem_sdiff.mp hc).1)
      · exact fun hf => hc (Finset.mem_union_left _ hf)
    · rcases hc with hc | ⟨-, hc⟩
      · exact fun hf => (Finset.mem_sdiff.mp hc).2 (Env.frz_subset_prot Γ Ω hf)
      · exact fun hf => hc (Finset.mem_union_right _ (Env.frz_subset_hidden Γ Ω hf))
  · exact absurd hi (Nat.not_le.mpr hcur)
  · exact ⟨hi, x, root, hb, hsp, ℓ, a₀, some a, τ_p_0, τ_p, w, hr.read_of_get_m364A hb,
      .inr ⟨P, S', α₁, hW', hslot⟩⟩

/-- **No realized site on a trigger at an outer binding** under `outer_mb_syn` and the slot
    burial: the premises of `leafSharedOuter_m206C`, of `deadRightUngated` at an outer binding and
    of every other `Env.ProgressOpen` row carrying `Env.SiteOnTrigger_m140D` at an outer binding are
    contradictory (triggers never enter activated content, `notArb_m208A`). -/
theorem Env.SiteOnTrigger_m140D.outer_false_m353I {Γ : BC.LftCtx} {Ω₀ Ω : Env} {i : Nat}
    {root : Value} {Qs : PathElems} (hst : Env.SiteOnTrigger_m140D D Δ Γ Ω₀ Ω i root Qs)
    (hi : Ω.curFrame.bindings.length ≤ i) (hhw : Env.HiddenWf Γ Ω)
    (hB : Env.OuterMbSyn_m353I Γ Ω) (hS : Env.OuterSlotSubjBuried_m355C Ω₀ Ω) : False := by
  obtain ⟨Z, ht, -, -⟩ := hst
  exact ht.outer_false_m358C hi hhw hB hS

/-- The walk-state core of `Env.ProgressPremises` (its last conjunct). -/
theorem Env.ProgressPremises.coreOmega1_m353I {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
    (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) :
    Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hpp
  exact h

/-- **Use 3: the premises of the former row `Env.ProgressOpen.leafSharedOuter_m206C` (deleted in
    round m386B, `reports/bc3-wB-m386.md`: vacuous at every use) are contradictory** given
    `outer_mb_syn` and the slot burial at the walk's state (round m366A: the first proved,
    `Env.OuterMbSyn_m353I.walkState_m366A`; the second, round m374A: proved,
    `Env.OuterSlotSubjBuried_m355C.walkState_m374A`, the row `Env.WalkOpen.slotBuried_m366A` deleted). -/
theorem Env.leafSharedOuter_vacuous_m353I {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
    (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {root : Value}
    {W : PathElems}
    (hst : Env.SiteOnTrigger_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i root W)
    (hi : Ω₁.curFrame.bindings.length ≤ i)
    (hB : Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁)
    (hS : Env.OuterSlotSubjBuried_m355C Ω₀ Ω₁) : False :=
  hst.outer_false_m353I hi hpp.coreOmega1_m353I.hiddenWf hB hS

/-- **Use 4 at an outer binding**: the premises of `Env.ProgressOpen.deadRightUngated` with the
    Dead-Right step's site at an outer binding are contradictory (same facts). -/
theorem Env.deadRightUngated_outer_vacuous_m353I {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
    (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁) {i : Nat} {root : Value}
    {Qs : PathElems}
    (hst : Env.SiteOnTrigger_m140D D Δ (Γ.endLifetimes Alpha) Ω₀ Ω₁ i root Qs)
    (hi : Ω₁.curFrame.bindings.length ≤ i)
    (hB : Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁)
    (hS : Env.OuterSlotSubjBuried_m355C Ω₀ Ω₁) : False :=
  hst.outer_false_m353I hi hpp.coreOmega1_m353I.hiddenWf hB hS

/-- **Use 2**: the residue `Env.exitLiveWalk_folded_descRes_m348A` has contradictory premises at
    an outer violator (round m402A: V1's clause; formerly outside activated content only). -/
theorem Env.descRes_outer_vacuous_m353I {Γ : BC.LftCtx} {E S : String → Prop}
    {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hout : Ω.OutsideCurFrame π) (hB : Env.OuterMbSyn_m353I Γ Ω) : False :=
  hv.outerMbSyn_false_m353I hout hB

/-! ### V1's exemption-free borrow clause (round m402A, N0 of `reports/bc3-wI-m399.md`)

Port of investigator m399I's `Tests/M399IVacScratch.lean` (kernel-checked there): m353I's V1
clause `Env.OuterMbSynA_m353I` (here `Env.OuterMbSynA_m399I`, `Environment/OuterMbSynKit367B.lean`),
its consumers at the exit walk,
and the frame split of the `Env.ActOtherOpen` rows. -/

/-- **Under V1's clause there is no outer exit-walk violator at all** (activated content
    included). -/
theorem Env.WalkViolator.outerMbSynA_false_m399I {Γ : BC.LftCtx} {E S : String → Prop}
    {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hout : Ω.OutsideCurFrame π) (hB : Env.OuterMbSynA_m399I Γ Ω) : False := by
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  rcases (hB π.pos x root π.projs ℓ α₀ (some α) τ_p_0 τ_p w hout hv.get hv.read).1
      (hhw.hidden_not_frozen_m147D α₀ hv.init_hidden)
      (fun hf => hv.init_unprot (Env.frz_subset_prot Γ Ω hf)) with h | h
  · exact h (Value.PinAlong.foldedSpine _ hv.pinAlong)
  · exact Value.PinnableAlong.not_insideFoldedHidingChain hv.get hv.pinnable
      (Value.InsideFoldedHidingChainAlong.toEnv hv.get h)

/-- **Every `hgap` disjunct of the row `Env.ActOtherOpen.rnfNorm` is outer** (m399I). -/
theorem Env.rnfNorm_gap_outer_m399I {Γ : BC.LftCtx} {Ω : Env} {π : Path} {root : Value}
    {Q R : PathElems} {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value}
    {img : BC.Ty}
    (hgap : (Ω.OutsideCurFrame π ∧
          ∃ (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
          (σ_0 σ : BC.Ty) (u : Value),
          R = R₁ ++ S ∧ S ≠ [] ∧ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∨
        (Ω.OutsideCurFrame π ∧ Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v ∧
          ¬ (root.FoldAbove_m350B Q ∧ ∀ ρ₀, β = some ρ₀ → ρ₀ ∈ Γ.frozen ∨ ρ₀ ∈ Ω.hidden)) ∨
        (Ω.OutsideCurFrame π ∧ ¬ BC.Ty.StructAt τ_f (PathElems.toBCS R) img ∧
          (∀ R₁ S, R = R₁ ++ S → S ≠ [] →
            ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∧
          Env.RnfRFLive_m52A D Δ Γ Ω root Q β τ_f γ v R ∧
          ¬ (root.FoldAbove_m350B Q ∧ Env.RnfRFLiveFH_m350B D Δ Γ Ω root Q β τ_f γ v R))) :
    Ω.OutsideCurFrame π := by
  rcases hgap with h | h | h
  · exact h.1
  · exact h.1
  · exact h.1

/-- **Every `hgap` disjunct of the row `Env.ActOtherOpen.rnfWrapOther` is outer** (m399I; the
    fourth through `Env.WdrUngatedOuter_m280A`). -/
theorem Env.rnfWrapOther_gap_outer_m399I {Γ : BC.LftCtx} {Ω : Env} {π : Path} {root : Value}
    {Q R : PathElems} {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value}
    {img : BC.Ty}
    (hgap : (Ω.OutsideCurFrame π ∧ ¬ BC.Ty.StructAt τ_f (PathElems.toBCS R) img ∧
          Env.RnfBotCross_m52A D Δ Γ Ω root Q β τ_f γ v R) ∨
        (Ω.OutsideCurFrame π ∧ Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v ∧
          ¬ (root.FoldAbove_m350B Q ∧ ∀ ρ₀, β = some ρ₀ → ρ₀ ∈ Γ.frozen ∨ ρ₀ ∈ Ω.hidden)) ∨
        (Ω.OutsideCurFrame π ∧ ¬ BC.Ty.StructAt τ_f (PathElems.toBCS R) img ∧
          Env.RnfRFLive_m52A D Δ Γ Ω root Q β τ_f γ v R ∧
          ¬ (root.FoldAbove_m350B Q ∧ Value.NoMbCross_m280A v R ∧
            Env.RnfRFLiveFH_m350B D Δ Γ Ω root Q β τ_f γ v R)) ∨
        (¬ Value.NoMbCross_m280A v R ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π)) :
    Ω.OutsideCurFrame π := by
  rcases hgap with h | h | h | h
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.2.1

/-- **The violator of the row `Env.ActOtherOpen.rest` is in activated content** (m399I; the R-NF
    rows' `Q ++ .loan :: .loan :: R` is the case `u = ARL`). -/
theorem Env.rest_inArl_m399I {root u : Value} {Q P' : PathElems}
    (hrK : Read root Q u) (hu : u.IsActivatedReserved) :
    root.InArlArbContent (Q ++ .loan :: P') := by
  refine ⟨Q, P', u, rfl, hrK, ?_⟩
  cases u with
  | activatedResBorrow α τ_p β τ_f c => exact .inl ⟨α, τ_p, β, τ_f, c, rfl⟩
  | activatedResLoan α τ_p τ_c β τ_f c => exact .inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  | _ => exact absurd hu (by simp [Value.IsActivatedReserved])

end BorrowCheck.LLBCA

end

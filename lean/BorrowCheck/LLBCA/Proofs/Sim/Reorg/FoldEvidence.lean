module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPins
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldContext
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize

/-!
# Kill-steps of dead mutable borrows from BC endability

A mutable borrow of the current frame whose current lifetime is dead has its content typed at
its promise, as soon as BC's `endable(Γ, Ω)` holds: the endable evidence of
`Reorg-EndLifetimes` (`Value.EndableEvidence`, with no lifetime to end) is carried from the
root binding down to the borrow. Used for the borrows that a hide makes subject to
`frozen_kill_steps`.
-/


@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

/-- BC endability only depends on the lifetime context up to equivalence. -/
theorem BC.Value.Endable.of_ctxLe {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx}
    (h₁ : BC.Ctx.Le Γ Γ') (h₂ : BC.Ctx.Le Γ' Γ) {τ : BC.Value}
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

/-- Every BC environment has an ending image. -/
theorem BC.Env.exists_endLifetimes {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    (Ξ : BC.LftCtx) (Ω : BC.Env) (hl : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) :
    ∃ Ω', BC.Env.EndLifetimes D Ξ Ω Ω' := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => exact ⟨⟨[]⟩, .nil⟩
      | cons p ps ih =>
          obtain ⟨⟨qs⟩, hqs⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
          obtain ⟨τ', hτ'⟩ := BC.Value.existsEndLifetimes hD Ξ p.2
            (hl p (List.mem_cons_self ..))
          exact ⟨⟨(p.1, τ') :: qs⟩, .cons ⟨rfl, hτ'⟩ hqs⟩

/-- BC's `endable` descends to the BC view of every value read along a visible path. -/
theorem Value.endable_visibleRead {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {c : Value} : ∀ {P : PathElems} {v : Value}, v.VisibleAlong P → Read v P c →
      v.toBC.Endable D Δ Γ → c.toBC.Endable D Δ Γ
  | [], v, _, hr, hend => by
      have h := hr.det (.base rfl rfl)
      subst h
      exact hend
  | e :: P, v, hvis, hr, hend => by
      obtain ⟨c', hc, hvis'⟩ := Value.visibleAlong_cons.mp hvis
      exact Value.endable_visibleRead hvis' (hr.after_child (Value.visibleChildAt_childAt hc))
        (Value.endable_visibleChild hc hend)

/-- Environment well-formedness of `sim_inv`, moved to `kill(Γ, Α)` at the permissive mode (the
    `wellFormed` component of `Env.SimInvariant.toReorgInvariantOf`). -/
theorem Env.SimInvariant.wellFormed_killSet {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha) :
    Env.WellFormed D Δ (Γ.killSet Alpha) Ω true := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
    have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    exact hhw.not_live
  have hfrozenSubset :
      Γ.frozen ⊆ (Γ.killSet Alpha).frozen := by
    rw [hgroup.killSet_frozen]
  have hallFrozen : ∀ {τ : BC.Value},
      τ.AllFrozen Γ → τ.AllFrozen (Γ.killSet Alpha) := by
    intro τ hτ
    have hopt : ∀ {β : Option BC.LftVar},
        BC.LftFrozenOptOrBound Γ β →
        BC.LftFrozenOptOrBound (Γ.killSet Alpha) β := by
      intro β hβ
      rcases β with _ | ⟨β⟩ | b
      · exact hβ
      · exact hfrozenSubset hβ
      · exact hβ
    induction τ using BC.Value.induct with
    | lit => simp only [BC.Value.AllFrozen]
    | var => simp only [BC.Value.AllFrozen]
    | tuple τs ihs =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        intro τ hmem
        exact ihs τ hmem (hτ τ hmem)
    | mutBorrow β τ_p τ_c ihp ihc =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, ihp hτ.2.1, ihc hτ.2.2⟩
    | shrBorrow β τ ih
    | mutLoan β τ ih
    | shrLoan β τ ih =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, ih hτ.2⟩
    | resLoan α p c β f ihp ihc ihf =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, hopt hτ.2.1, ihp hτ.2.2.1, ihc hτ.2.2.2.1, ihf hτ.2.2.2.2⟩
    | resBorrow α p β f ihp ihf =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨hopt hτ.1, hopt hτ.2.1, ihp hτ.2.2.1, ihf hτ.2.2.2⟩
    | box τ ih =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ih hτ
    | fnPtr n C τs τ ihs ih =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨fun α hα => hfrozenSubset (hτ.1 α hα),
          fun τ' hτ' => ihs τ' hτ' (hτ.2.1 τ' hτ'), ih hτ.2.2⟩
    | adt T αs τs ihs =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨fun β hβ => hopt (hτ.1 β hβ),
          fun τ' hτ' => ihs τ' hτ' (hτ.2 τ' hτ')⟩
    | cons T n τs υs ihτ ihυ =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact fun υ hυ => ihυ υ hυ (hτ υ hυ)
    | bot => simp only [BC.Value.AllFrozen]
    | symbolic => simp only [BC.Value.AllFrozen]
    | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
        simp only [BC.Value.AllFrozen] at hτ ⊢
        exact ⟨ih₀ hτ.1, ih₁ hτ.2⟩
  have hfrozenCtx :
      BC.Ctx.Le Γ.frozenOnly (Γ.killSet Alpha).frozenOnly := by
    constructor
    · intro c hc
      have hc := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftLe.assum (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
        ⟨hfrozenSubset hc.1, hfrozenSubset hc.2.1,
          (BC.Ctx.Le.killSet_self Γ Alpha).lftLe hc.2.2⟩)
    · intro β hβ
      exact BC.LftDead.mem (fun hlive => hβ (Finset.mem_filter.mp hlive).1)
  exact
    Env.WellFormed.mono (BC.Ctx.Le.killSet_self Γ Alpha)
      hfrozenSubset
      (fun hmode => absurd hmode (by simp))
      (fun hlookup => hallFrozen (hwf.tyVarsWf.frozen hlookup))
      (fun hconstraint => by
        obtain ⟨τ, hlookup, hforget⟩ :=
          hwf.tyVarsWf.forget hconstraint
        exact ⟨τ, hlookup, hforget.mono hfrozenCtx⟩)
      hX (fun x hx hl => hX x hx (Finset.mem_filter.mp hl).1)
      hwf.toWellFormed.mono_allowDead

/-- **The kill-step of a dead mutable borrow from BC endability.** In an environment of the
    simulation whose BC view is endable, a mutable borrow of the current frame with a dead
    current lifetime has its content typed at its promise. -/
theorem Env.SimInvariant.deadMutBorrow_of_endable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hall : BC.Endable D Δ.toBC Γ Ω.toBC)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hcur : π.pos < Ω.curFrame.bindings.length) (hdead : BC.LftDead Γ α)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ) (hfr : (Env.hctx Γ Ω).frozen ⊆ Γ.frozen) :
    HasType D Δ Γ ∅ w τ_p := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hgroup : BC.NoOutliveFrozen Γ ∅ := fun a ha => by
    rw [BC.LftCtx.killSet_empty]
    exact Γ.frozenLive ha
  have hall' : BC.Endable D Δ.toBC (Γ.killSet ∅) Ω.toBC := by
    rw [BC.LftCtx.killSet_empty]
    exact hall
  obtain ⟨Ω'_r, hend⟩ := BC.Env.exists_endLifetimes hD (Γ.killSet ∅) Ω.toBC (by
    intro p hp
    simp only [Env.toBC, bindingsToBC, List.mem_filterMap] at hp
    obtain ⟨⟨b, v⟩, hm, hb⟩ := hp
    cases b with
    | named x =>
        simp only [Option.some.injEq] at hb
        subst hb
        exact ((hwf.bindingsWf _ (Env.mem_bindings_of_mem_curFrame hm)).weak hD).toBCWF
    | anon => simp at hb)
  have hri : Env.ReorgInvariant D Δ Γ ∅ Ω'_r Ω := hinv.toReorgInvariant hgroup hall' hend
  have hLE : Endable D Δ (Γ.killSet ∅) Ω :=
    Env.SimInvariant.endable_of_toBC hwf hgroup hinv.varFrozen hall'
  cases hr with
  | @base root hlook hinner =>
      obtain ⟨binding, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
      have hmem : binding ∈ Ω.bindings := List.mem_of_getElem? hget
      have hmemCur : binding ∈ Ω.curFrame.bindings :=
        List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
      have hrootRead : EnvRead Ω ⟨π.pos, []⟩ root := EnvRead.base hlook (Read.base rfl rfl)
      have hrootWf :=
        Env.wellFormed_read_at hri.wellFormed.bindingsWf hrootRead hri.wellFormed.declsWf
      have hrootValid := hri.allValid.read hrootRead
      obtain ⟨binder, root'⟩ := binding
      change root' = root at hroot
      subst root'
      have hclK : BC.Ctx.Le (Env.hctx (Γ.killSet ∅) Ω) (Γ.killSet ∅) := by
        rw [BC.LftCtx.killSet_empty]
        exact hcl
      have hfrK : (Env.hctx (Γ.killSet ∅) Ω).frozen ⊆ (Γ.killSet ∅).frozen := by
        rw [BC.LftCtx.killSet_empty]
        exact hfr
      have hev : root.EndableEvidence D Δ Γ (Γ.extend Ω.hidden []) ∅ := by
        cases binder with
        | named x => exact .endable rfl (hLE hmemCur)
        | anon =>
            exact .forgettable rfl hclK (hri.anonDroppable (b := .anon) (v := root) hmem rfl)
      have htarget : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hlook hinner
      have hevt := hri.read_endableEvidence hclK hfrK hclK hrootRead hrootWf hrootValid hev hinner
      have hfact := hevt.targetFact hD hclK
        (Env.wellFormed_read_at hri.wellFormed.bindingsWf htarget hri.wellFormed.declsWf)
        (hri.allValid.read htarget) (ℓ := ℓ) (.inl ⟨α₀, α, τ_p_0, τ_p, w, rfl⟩)
      rcases hfact with ⟨a₀, a, p₀, p, c, heq, hty⟩ | ⟨vis, a₀, a, f, fs, heq, -⟩
      · injection heq with _ _ ha _ hp hc
        subst ha hp hc
        have h := hty (by rw [BC.LftCtx.killSet_empty]; exact hdead)
        rwa [BC.LftCtx.killSet_empty] at h
      · cases heq

/-- **The endable-evidence reader in `Env.hctx`** (indexed by the
    well-formedness context). The endable evidence is taken with base `Env.hctx Γ Ω`, whose kill
    context is `(Env.hctx Γ Ω).killSet γ⃗ = Env.hctx (kill(Γ, γ⃗)) Ω` (`Env.hctx_killSet_filter`;
    `γ⃗` is live, so not hidden). There the named views are endable
    (`BC.Value.Endable.hctx_of_not_mem`) and the anonymous bindings forgettable, as stored
    (`anon_droppable` is read in `Env.hctx Γ Ω`, below its kill context). Body-independent:
    the conclusion stays in `Env.hctx`; a caller that needs it lower must lower once, at the end. -/
theorem Env.SimInvariant.mutBorrow_killSetW_of_endable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {γs : List Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hh : HideCtx Γ γs) {pos : Nat} {Q : PathElems}
    {c : Value} (hρ : EnvRead Ω ⟨pos, Q⟩ c)
    (hsrc : (c.toBC.Endable D Δ.toBC Γ ∧ ∀ a ∈ c.toBC.lifetimes, a ∉ γs ∧ a ∉ Ω.hidden) ∨
      (Q = [] ∧ Ω.bindings[pos]? = some (.anon, c)))
    {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hdead : BC.LftDead ((Env.hctx Γ Ω).killSet γs.toFinset) α) :
    HasType D Δ ((Env.hctx Γ Ω).killSet γs.toFinset) ∅ w τ_p := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
    have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    exact hhw.not_live
  have hγX : ∀ a ∈ γs.toFinset, a ∉ Ω.hidden := fun a ha hx =>
    hX a hx (hh.live ha)
  have hgroup : BC.NoOutliveFrozen Γ γs.toFinset := fun a ha =>
    hh.mem_kill_live.mpr ⟨Γ.frozenLive ha, fun hg => by
      have hm : a ∈ γs.toFinset ∩ Γ.frozen :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hg, ha⟩
      rw [hh.notFrozen] at hm
      simp at hm⟩
  have hK : (Env.hctx Γ Ω).killSet γs.toFinset = Env.hctx (Γ.killSet γs.toFinset) Ω := by
    rw [← Env.hctx_killSet_filter hX hgroup, Finset.filter_true_of_mem hγX]
  have hXK : ∀ x ∈ Ω.hidden, x ∉ (Γ.killSet γs.toFinset).live := fun x hx hl =>
    hX x hx (hh.mem_kill_live.mp hl).1
  have hgroupW : BC.NoOutliveFrozen (Env.hctx Γ Ω) γs.toFinset := fun a ha => by
    rw [hK]
    exact (Env.hctx_live_mem_iff _ _ a).mpr ((Env.mem_hctx_frozen ha).imp (hgroup a) id)
  have hwfK : Env.WellFormed D Δ ((Env.hctx Γ Ω).killSet γs.toFinset) Ω true := by
    rw [hK]
    exact (hinv.wellFormed_killSet hgroup).congr_hctx (Env.hctx_idem _ _).symm
      (TyVarCtx.WellFormed.hctx_of_declsWf hD hXK (hinv.wellFormed_killSet hgroup).tyVarsWf)
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) ((Env.hctx Γ Ω).killSet γs.toFinset) :=
    BC.Ctx.Le.killSet_self _ _
  have hfr : (Env.hctx Γ Ω).frozen ⊆ ((Env.hctx Γ Ω).killSet γs.toFinset).frozen := by
    rw [hgroupW.killSet_frozen]
  obtain ⟨Α, hcwf⟩ := hwf.toWellFormed.readValue_hctx hρ
  have hev : c.EndableEvidence D Δ (Env.hctx Γ Ω) (Γ.extend Ω.hidden []) γs.toFinset := by
    rcases hsrc with ⟨hend, hcγ⟩ | ⟨rfl, hget⟩
    · have hLE : BC.Ctx.LeExcept γs.toFinset (Γ.killSet γs.toFinset) Γ :=
        ⟨fun c hc => .assum (Finset.mem_filter.mp hc).1, fun x hx hnl =>
          .mem fun hl => hnl (hh.mem_kill_live.mpr ⟨hl, fun hg => hx (List.mem_toFinset.mpr hg)⟩)⟩
      have hendK := BC.Value.Endable.of_leExcept (BC.Ctx.Le.killSet_self Γ γs.toFinset) hLE hend
        (fun z hz hzi => (hcγ z hzi).1 (List.mem_toFinset.mp hz))
      have hendKW := BC.Value.Endable.hctx_of_not_mem (Ω := Ω) hD hendK
        (fun x hx hm => (hcγ x hm).2 hx) (hcwf.weak hD).toBCWF.toL (hcwf.weak hD).toBC_closed
      rw [← hK] at hendKW
      exact .endable rfl (Value.Endable.of_toBC rfl (fun _ h => h) hcwf hgroupW hendKW)
    · exact .forgettable rfl hle
        (hinv.core.anonDroppable (b := .anon) (v := c) (by
          simpa [Env.consAnonList] using List.mem_of_getElem? hget) rfl)
  have hcl : BC.Ctx.Le (Env.hctx ((Env.hctx Γ Ω).killSet γs.toFinset) Ω)
      ((Env.hctx Γ Ω).killSet γs.toFinset) := by
    rw [hK, Env.hctx_idem]
    exact BC.Ctx.Le.refl _
  have hevt := Value.EndableEvidence.readOf hwfK hgroupW hle hfr hcl hρ hcwf
    (hwf.allLive.read hρ) hev hr
  obtain ⟨Α', hmwf⟩ := hwf.toWellFormed.readValue_hctx (hρ.append hr)
  have hfact := hevt.targetFact hD hle hmwf (hwf.allLive.read (hρ.append hr)) (ℓ := ℓ)
    (.inl ⟨α₀, α, τ_p_0, τ_p, w, rfl⟩)
  rcases hfact with ⟨a₀, a, p₀, p, c', heq, hty⟩ | ⟨vis, a₀, a, f, fs, heq, -⟩
  · injection heq with _ _ ha _ hp hc
    subst ha hp hc
    exact hty hdead
  · cases heq

/-- `mutBorrow_killSetW_of_endable` below a visible value of the current frame: the BC view of a visible value of a named binding mentions
    no hidden lifetime (`hidden_wf`). -/
theorem Env.SimInvariant.mutBorrow_killSetW_of_visible {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {γs : List Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hh : HideCtx Γ γs)
    (hall : BC.Endable D Δ.toBC Γ Ω.toBC) {pos : Nat} {Q : PathElems} {c : Value}
    (hρ : EnvRead Ω ⟨pos, Q⟩ c) (hvis : Ω.VisiblePath ⟨pos, Q⟩)
    (hcur : pos < Ω.curFrame.bindings.length) (hcγ : ∀ a ∈ c.toBC.lifetimes, a ∉ γs)
    {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hdead : BC.LftDead ((Env.hctx Γ Ω).killSet γs.toFinset) α) :
    HasType D Δ ((Env.hctx Γ Ω).killSet γs.toFinset) ∅ w τ_p := by
  obtain ⟨x, root, hget, hvroot⟩ := hvis
  change Ω.bindings[pos]? = _ at hget
  have hmemCur : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings :=
    List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
  have hroot : root.toBC.Endable D Δ.toBC Γ := hall (x, root.toBC) (bindingsToBC_mem_named hmemCur)
  have hrc : Read root Q c := by
    cases hρ with
    | base hl hrd =>
        change Ω.lookup pos = _ at hl
        rw [show Ω.lookup pos = some root by simp [Env.lookup, hget]] at hl
        cases hl
        exact hrd
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hfree : ∀ a ∈ c.toBC.lifetimes, a ∉ Ω.hidden := fun a ha hx => by
    have hin : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx, Read.toBC_lifetimes_subset hrc hvroot ha⟩
    rw [hhw.2.2.1 x root (List.mem_of_getElem? hget)] at hin
    simp at hin
  exact hinv.mutBorrow_killSetW_of_endable hh hρ
    (.inl ⟨Value.endable_visibleRead hvroot hrc hroot, fun a ha => ⟨hcγ a ha, hfree a ha⟩⟩) hr
    hdead

end BorrowCheck.LLBCA

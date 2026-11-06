module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple

@[expose] public section

namespace BorrowCheck.LLBCA

/-- BC endability in `Γ` holds in `Γ ∪ {X, ∅}` for a type that does not mention a lifetime of
    `X`: a lifetime dead in `Γ ∪ {X, ∅}` is dead in `Γ`, and the subtyping and forgettability
    premises transfer (`BC.Subtype.extend_nil_of_not_mem`,
    `BC.Forgettable.extend_nil_of_not_mem`). -/
theorem BC.Value.Endable.extend_nil_of_not_mem {Δ : TyVarCtx} {Γ : BC.LftCtx}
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

/-! ### The kill side through `Ξ`

A `ReorgEnd` step decides deadness in `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`, where its callers state
its local facts. The relaxed endability `EndableOrNoHard` of the phase invariant is stated in
`kill(Γ, Α)`. The kill side of a step is therefore obtained by lifting the endability of the source
to `Ξ`, transporting it there with the step's local facts (`Preservation/Preserve.lean`), and
lowering the result back to `kill(Γ, Α)`. The named bindings of the current frame have BC views
without hidden lifetimes (`hidden_wf_end`), so their endability goes both ways; the covers of
`Value.HardCovered` are stated in `Ξ` in both. -/

/-- `Γ ∪ {X, ∅}` weakens `Γ` except on `X`. -/
theorem BC.Ctx.LeExcept.extend_nil_self (K : BC.LftCtx) (X : List Lifetime) :
    BC.Ctx.LeExcept X.toFinset K (K.extend X []) :=
  ⟨fun _ hc => BC.LftLe.assum (BC.LftCtx.mem_extend_nil_constraints.mpr hc),
    fun x hx hn => BC.LftDead.mem fun hl => by
      rcases (BC.LftCtx.extend_nil_live K X x).1 hl with h | h
      · exact hn h
      · exact hx (List.mem_toFinset.mpr h)⟩

/-- The named bindings of the current frame do not mention a hidden lifetime in their BC view. -/
private theorem Env.HiddenWfEnd.named_free {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Env.HiddenWfEnd Γ Alpha Ω) {X : List Lifetime} (hX : ∀ a ∈ X, a ∈ Ω.hidden)
    {x : String} {v : Value} (hmem : (BC.Binder.named x, v) ∈ Ω.curFrame.bindings) :
    ∀ a ∈ X, a ∉ v.toBC.lifetimes := fun a ha hm => by
  have hmemΩ : (BC.Binder.named x, v) ∈ Ω.bindings := by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_left _ hmem
  have hin : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hX a ha), hm⟩
  rw [h.2.2.1 x v hmemΩ] at hin
  simp at hin

/-- **The endability of the phase invariant, lifted to `Ξ`**: the named bindings endable in
    `kill(Γ, Α)` are endable in `Ξ` (BC-view agreement); the covers are stated in `Ξ`. -/
theorem Env.ReorgInvariant.endableOrNoHardΞ {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    Env.EndableOrNoHard D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
      ((Γ.killSet Alpha).extend Ω.hidden []) Ω := by
  have hD := hinv.wellFormed.declsWf
  intro x v hmem
  have hmemΩ : (BC.Binder.named x, v) ∈ Ω.bindings := by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_left _ hmem
  have hwf := hinv.wellFormed.bindingsWf _ hmemΩ
  rcases hinv.endable hmem with hend | hnh | hcov
  · have hbc := BC.Value.Endable.extend_nil_of_not_mem (X := Ω.hidden) hD
      (Value.Endable.toBC hwf hend) (hinv.hiddenWf.named_free (fun _ h => h) hmem)
      (hwf.weak hD).toBCWF.toL (hwf.weak hD).toBC_closed
    have h := Value.Endable.of_toBC (Γ := (Γ.killSet Alpha).extend Ω.hidden []) (Alpha := ∅)
      rfl (subset_refl _) hwf
      (fun α hα => by
        rw [BC.LftCtx.killSet_empty]
        exact ((Γ.killSet Alpha).extend Ω.hidden []).frozenLive hα)
      (by rw [BC.LftCtx.killSet_empty]; exact hbc)
    rw [BC.LftCtx.killSet_empty] at h
    exact .inl h
  · exact .inr (.inl hnh)
  · exact .inr (.inr hcov)

/-- **The endability in `Ξ` of a target environment, lowered to `kill(Γ, Α)`**: the named
    bindings of the current frame mention no hidden lifetime (`hidden_wf_end`); the covers are
    stated in `Ξ`. -/
theorem Env.ReorgInvariant.endableOrNoHard_lower {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hhw' : Env.HiddenWfEnd Γ Alpha Ω')
    (hbw : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden []) ∅ true)
    (h : Env.EndableOrNoHard D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
      ((Γ.killSet Alpha).extend Ω.hidden []) Ω') :
    Env.EndableOrNoHard D Δ (Γ.killSet Alpha) ((Γ.killSet Alpha).extend Ω'.hidden []) Ω' := by
  rw [BC.LftCtx.extend_nil_congr _ hhid]
  intro x v hmem
  have hmemΩ : (BC.Binder.named x, v) ∈ Ω'.bindings := by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_left _ hmem
  have hwf := hbw _ hmemΩ
  rcases h hmem with hend | hnh | hcov
  · have hbc := Value.Endable.toBC (Γ := (Γ.killSet Alpha).extend Ω.hidden []) (Alpha := ∅) hwf
      (by rw [BC.LftCtx.killSet_empty]; exact hend)
    rw [BC.LftCtx.killSet_empty] at hbc
    have hfree := hhw'.named_free (fun a ha => (hhid a).2 ha) hmem
    have hk := BC.Value.Endable.of_leExcept (BC.Ctx.Le.extend_nil _ _)
      (BC.Ctx.LeExcept.extend_nil_self _ Ω.hidden) hbc
      (fun z hz hm => hfree z (List.mem_toFinset.mp hz) hm)
    refine .inl (Value.Endable.of_toBC rfl ?_ hwf hinv.group hk)
    intro a ha
    rw [BC.LftCtx.extend_nil_frozen] at ha
    classical
    exact (Finset.mem_filter.mp ha).1
  · exact .inr (.inl hnh)
  · exact .inr (.inr hcov)

/-- One `ReorgEnd` step that rewrites a single value in place, deciding deadness in
    `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`: the local facts of the replacement are given in `Ξ`,
    the BC ending of the target in `kill(Γ, Α)`. -/
theorem Env.ReorgInvariant.preserve_end_write {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω.hidden []))
    {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hstep : DirectReorgEnd D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω Ω')
    (htransform :
      old.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
          (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π) true →
      Value.EndTransform D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
        (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π) Ω.loanSet old new)
    /- The `ForgetSide`-guarded form of the forgettability transport (z15): the
       caller may assume that the write position's own index and the index `Α` at
       which forgettability is asked are reconciled. The unguarded form implies it. -/
    (hnewForget : ∀ {Γe : BC.LftCtx},
      EndFieldCtx (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅)
        (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅) Γe →
      ∀ {Α : BC.LftSet} {inside : Bool},
      ForgetSide ((Γ.killSet Alpha).extend Ω.hidden []) ∅
          (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π) Α inside old →
      Forgettable D Δ Γe Α inside old →
      Forgettable D Δ Γe Α inside new)
    (hback : ∀ {Γe : BC.LftCtx},
      EndFieldCtx (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅)
        (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅) Γe →
      BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC)
    (hnewEndable :
      old.Endable D Δ ((Γ.killSet Alpha).extend Ω.hidden []) →
      new.Endable D Δ ((Γ.killSet Alpha).extend Ω.hidden []))
    (hnewFrozen :
      old.Frozen ((Γ.killSet Alpha).extend Ω.hidden []) →
      new.Frozen ((Γ.killSet Alpha).extend Ω.hidden []))
    /- The hard heads of the replacement, in `Ξ`, for the kill side transported in `Ξ`. -/
    (hnewNoHard : old.NoHardPendingIn ((Γ.killSet Alpha).extend Ω.hidden []) →
      new.NoHardPendingIn ((Γ.killSet Alpha).extend Ω.hidden []))
    (hnewCovered : old.HardHeadLive ((Γ.killSet Alpha).extend Ω.hidden []) →
      (∀ e c, old.childAt e = some c →
        c.HardCovered D Δ
          ((Γ.killSet Alpha).extend Ω.hidden [])) →
      new.HardCovered D Δ
        ((Γ.killSet Alpha).extend Ω.hidden []))
    (hnewKill : ¬ old.HardHeadLive ((Γ.killSet Alpha).extend Ω.hidden []) →
      old.KillStepCovered D Δ
        ((Γ.killSet Alpha).extend Ω.hidden []) →
      new.HardCovered D Δ
        ((Γ.killSet Alpha).extend Ω.hidden []))
    (hvalid' : Env.AllValidLifetimes Γ Ω')
    (hend' : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r)
    (hnoVar : PathElem.var ∉ π.projs)
    (hpayloads : Call.varPayloads new = Call.varPayloads old) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow ((Γ.killSet Alpha).extend Ω'.hidden []) := by
  have hD := hinv.wellFormed.declsWf
  obtain ⟨hhidMem, hhw'⟩ := Env.HiddenWfEnd.reorgEnd_selfref (.single hstep) hinv.hiddenWf
  have hX := Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha
  have hX' : ∀ x ∈ Ω'.hidden, x ∉ (Γ.killSet Alpha).live :=
    fun x hx => hX x ((hhidMem x).1 hx)
  have hctx : (Γ.killSet Alpha).extend Ω'.hidden [] = (Γ.killSet Alpha).extend Ω.hidden [] :=
    BC.LftCtx.extend_nil_congr _ hhidMem
  have hk0 := BC.LftCtx.killSet_empty ((Γ.killSet Alpha).extend Ω.hidden [])
  have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ ((Γ.killSet Alpha).extend Ω.hidden []).live :=
    fun x hx => (BC.LftCtx.extend_nil_live _ _ x).2 (Or.inr hx)
  have hwfΞ : Env.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω true :=
    (Env.WellFormed.extend_hidden_iff hX).mpr hinv.wellFormed
  have hnewVal : new.AllValidLifetimes (Γ.extend Ω.hidden []) := by
    have h := hvalid'.read hwrite.read_written
    rwa [BC.LftCtx.extend_nil_congr Γ hhidMem] at h
  have hnewWf : ∀ {mode : Bool}, (true = true → mode = true) →
      old.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
        (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π) mode →
      new.WellFormed D Δ ((Γ.killSet Alpha).extend Ω.hidden [])
        (Ω.alphaAt ((Γ.killSet Alpha).extend Ω.hidden []) π) mode := by
    intro mode hm
    have hmt : mode = true := hm rfl
    subst hmt
    exact fun hwf => (htransform hwf).targetWf
  have htargetRootWf : ∀ {root target : Value},
      Ω.lookup π.pos = some root →
      Write root π.projs new target →
      target.WellFormed D Δ (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅) ∅ true := by
    intro root target hlook hwriteValue
    /- At the root the environment-level descent index is the value-level one. -/
    simp only [Env.alphaAt, hlook] at hnewWf hnewForget
    obtain ⟨⟨binder, root₀⟩, hget, hvalue⟩ :=
      Option.map_eq_some_iff.mp hlook
    simp only at hvalue
    subst root₀
    have hrootWf :=
      hinv.wellFormed.bindingsWf (binder, root) (List.mem_of_getElem? hget)
    rw [← hk0] at hrootWf
    refine (Value.endWrite_preserves_transport_side (hidden := true) hD (EndFieldCtx.self _)
      hrootWf (fun hhidden => by simp at hhidden)
      (by
        cases hread with
        | base hlook' hreadValue =>
            have hrootEq :=
              Option.some.inj (hlook.symm.trans hlook')
            subst root
            exact hreadValue)
      hwriteValue (fun {mode} hm => by rw [hk0]; exact hnewWf (fun _ => hm rfl))
      (fun {_} hΓe {_} {_} hs hf => hnewForget hΓe (by simp only [ForgetSide, hk0] at hs ⊢; exact hs) hf) ?_ ?_
      (fun {_} hΓe => hback hΓe) (hinv.allValid (binder, root) (List.mem_of_getElem? hget)) hnewVal
      (fun η h => by rw [hk0]; exact hliveΞ η (Env.mem_hidden_of_lookup hlook η h))).wellFormed
    · rw [hk0]
      exact hnewEndable
    · rw [hk0]
      exact hnewFrozen
  have hrootPres := hwrite.endWrite_rootPreserves
    (by rw [hk0]; exact hwfΞ) (by rw [hk0]; exact hnosb) hread
    (by rw [hk0]; exact htransform) htargetRootWf
    hstep.symbolicOrigin hstep.conditionalOrigin
    (by rw [hk0]; exact hliveΞ) (by rw [hk0]; exact fun x hx => hliveΞ x ((hhidMem x).1 hx))
  rw [hk0] at hrootPres
  obtain ⟨hwf'Ξ, hnosb'⟩ := hrootPres
  have hwf' : Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true := by
    rw [← hctx] at hwf'Ξ
    exact (Env.WellFormed.extend_hidden_iff hX').mp hwf'Ξ
  have hpinLinks' : Env.PinnedLinks D Δ (Γ.killSet Alpha) Ω' := by
    have h := hwrite.endWrite_pinnedLinksAt
      (by rw [hk0]; exact hwfΞ) hread (by rw [hk0]; exact htransform) htargetRootWf
      (by rw [hk0]; exact hliveΞ) hwf'.borrowUnique (by rw [hk0]; exact hinv.pinnedLinks.at)
    rw [hk0] at h
    exact h.toPinnedLinks_of_hidden hhidMem
  have hhidΩ : ∀ η ∈ Ω.hidden, η ∈ (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅).live := by
    rw [hk0]
    exact hliveΞ
  have hpres := hwrite.endWrite_preserves_transport_side
    (Γ := (Γ.killSet Alpha).extend Ω.hidden []) (Alpha := ∅) (Γh := (Γ.killSet Alpha).extend Ω.hidden [])
    hD (EndFieldCtx.self _)
    (by rw [hk0]; exact hinv.wellFormed.bindingsWf) (by rw [hk0]; exact hinv.endableOrNoHardΞ)
    (by rw [hk0]; exact hinv.anonDroppable) hread
    (fun {mode} hm => by rw [hk0]; exact hnewWf (fun _ => hm rfl))
    (fun {_} hΓe {_} {_} hs hf =>
      hnewForget hΓe (by simp only [ForgetSide, hk0] at hs ⊢; exact hs) hf)
    (by rw [hk0]; exact hnewEndable) hnewNoHard hnewCovered
    (hback (by rw [hk0]; exact EndFieldCtx.self _)) hnewKill
    (by rw [hk0]; exact hnewFrozen) (fun {_} hΓe => hback hΓe) hinv.allValid hnewVal hhidΩ
  have hbw' := hpres.bindingsWf
  have hall' : Env.EndableOrNoHard D Δ (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅)
      ((Γ.killSet Alpha).extend Ω.hidden []) Ω' := fun {_} {_} hm => hpres.endable hm
  have hdrop'' : Env.AnonDroppable D Δ (((Γ.killSet Alpha).extend Ω.hidden []).killSet ∅) Ω' :=
    fun {_} {_} hm hb => hpres.anonDroppable hm hb
  rw [hk0] at hbw' hall' hdrop''
  have hendable' : Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
      ((Γ.killSet Alpha).extend Ω'.hidden []) Ω' :=
    hinv.endableOrNoHard_lower hhidMem hhw' hbw' hall'
  have hdrop' : Env.AnonDroppable D Δ ((Γ.killSet Alpha).extend Ω.hidden []) Ω' := hdrop''
  rw [hctx]
  exact ⟨⟨hinv.group, hendable',
    hvalid', ⟨Ω'.toBC, rfl, hend'⟩,
    hwf', by rw [hctx]; exact hdrop',
    Env.CyclicResPairsUnderVar.envWrite_no_var hinv.cyclicResPairsUnderVar hinv.wellFormed hwf'
      hread hwrite hnoVar hpayloads,
    hstep.borrowDepAcyclic hinv.borrowDepAcyclic,
    hhw', hpinLinks'⟩,
    hnosb'⟩

end BorrowCheck.LLBCA

end

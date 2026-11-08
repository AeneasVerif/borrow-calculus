module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The kill side through `Ξ`

A `ReorgEnd` step decides deadness in `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`, where its callers state
its local facts. The relaxed endability `EndableOrNoHard` of the phase invariant is stated in
`kill(Γ, Α)`. The kill side of a step is therefore obtained by lifting the endability of the source
to `Ξ`, transporting it there with the step's local facts (`Preservation/Preserve.lean`), and
lowering the result back to `kill(Γ, Α)`. The named bindings of the current frame have BC views
without hidden lifetimes (`hidden_wf_end`), so their endability goes both ways; the covers of
`Value.HardCovered` are stated in `Ξ` in both. -/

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
    Env.EndableOrNoHard D Δ (Env.wfCtx (Γ.killSet Alpha) Ω)
      (Env.wfCtx (Γ.killSet Alpha) Ω) Ω := by
  have hD := hinv.wellFormed.declsWf
  intro x v hmem
  have hmemΩ : (BC.Binder.named x, v) ∈ Ω.bindings := by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_left _ hmem
  have hwf := hinv.wellFormed.bindingsWf _ hmemΩ
  rcases hinv.endable hmem with hend | hnh | hcov
  · have hbc := BC.Value.Endable.wfCtx_of_not_mem (Ω := Ω) hD
      (Value.Endable.toBC hwf hend) (hinv.hiddenWf.named_free (fun _ h => h) hmem)
      (hwf.weak hD).toBCWF.toL (hwf.weak hD).toBC_closed
    have h := Value.Endable.of_toBC (Γ := Env.wfCtx (Γ.killSet Alpha) Ω) (Alpha := ∅)
      rfl (subset_refl _) hwf
      (fun α hα => by
        rw [BC.LftCtx.killSet_empty]
        exact (Env.wfCtx (Γ.killSet Alpha) Ω).frozenLive hα)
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
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hW : Env.wfCtx (Γ.killSet Alpha) Ω' = Env.wfCtx (Γ.killSet Alpha) Ω)
    (hhw' : Env.HiddenWfEnd Γ Alpha Ω')
    (hbw : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ (Env.wfCtx (Γ.killSet Alpha) Ω) ∅ true)
    (h : Env.EndableOrNoHard D Δ (Env.wfCtx (Γ.killSet Alpha) Ω)
      (Env.wfCtx (Γ.killSet Alpha) Ω) Ω') :
    Env.EndableOrNoHard D Δ (Γ.killSet Alpha) (Env.wfCtx (Γ.killSet Alpha) Ω') Ω' := by
  rw [hW]
  intro x v hmem
  have hmemΩ : (BC.Binder.named x, v) ∈ Ω'.bindings := by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_left _ hmem
  have hwf := hbw _ hmemΩ
  rcases h hmem with hend | hnh | hcov
  · have hbc := Value.Endable.toBC (Γ := Env.wfCtx (Γ.killSet Alpha) Ω) (Alpha := ∅) hwf
      (by rw [BC.LftCtx.killSet_empty]; exact hend)
    rw [BC.LftCtx.killSet_empty] at hbc
    have hfree := hhw'.named_free (fun a ha => (hhid a).2 ha) hmem
    have hk := BC.Value.Endable.of_wfCtx_of_not_mem hbc hfree
    /- The variable payloads of `v` have to be frozen in `K`: read off the body
       (`Env.wfCtx_frozen_subset`); see `Value.Endable.of_toBC_vars` for the body-independent form. -/
    refine .inl (Value.Endable.of_toBC rfl ?_ hwf hinv.group hk)
    intro a ha
    classical
    exact (Finset.mem_filter.mp (Env.wfCtx_frozen_subset _ _ ha)).1
  · exact .inr (.inl hnh)
  · exact .inr (.inr hcov)

/-- One `ReorgEnd` step that rewrites a single value in place, deciding deadness in
    `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`: the local facts of the replacement are given in `Ξ`,
    the BC ending of the target in `kill(Γ, Α)`. -/
theorem Env.ReorgInvariant.preserve_end_write {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.wfCtx (Γ.killSet Alpha) Ω))
    {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hstep : DirectReorgEnd D Δ (Env.wfCtx (Γ.killSet Alpha) Ω) Ω Ω')
    (htransform :
      old.WellFormed D Δ (Env.wfCtx (Γ.killSet Alpha) Ω)
          (Ω.alphaAt (Env.wfCtx (Γ.killSet Alpha) Ω) π) true →
      Value.EndTransform D Δ (Env.wfCtx (Γ.killSet Alpha) Ω)
        (Ω.alphaAt (Env.wfCtx (Γ.killSet Alpha) Ω) π) Ω.loanSet old new)
    /- The `ForgetSide`-guarded form of the forgettability transport (z15): the
       caller may assume that the write position's own index and the index `Α` at
       which forgettability is asked are reconciled. The unguarded form implies it. -/
    (hnewForget : ∀ {Γe : BC.LftCtx},
      EndFieldCtx ((Env.wfCtx (Γ.killSet Alpha) Ω).killSet ∅)
        ((Env.wfCtx (Γ.killSet Alpha) Ω).killSet ∅) Γe →
      ∀ {Α : BC.LftSet} {inside : Bool},
      ForgetSide (Env.wfCtx (Γ.killSet Alpha) Ω) ∅
          (Ω.alphaAt (Env.wfCtx (Γ.killSet Alpha) Ω) π) Α inside old →
      Forgettable D Δ Γe Α inside old →
      Forgettable D Δ Γe Α inside new)
    (hback : ∀ {Γe : BC.LftCtx},
      EndFieldCtx ((Env.wfCtx (Γ.killSet Alpha) Ω).killSet ∅)
        ((Env.wfCtx (Γ.killSet Alpha) Ω).killSet ∅) Γe →
      BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC)
    (hnewEndable :
      old.Endable D Δ (Env.wfCtx (Γ.killSet Alpha) Ω) →
      new.Endable D Δ (Env.wfCtx (Γ.killSet Alpha) Ω))
    (hnewFrozen :
      old.Frozen (Env.wfCtx (Γ.killSet Alpha) Ω) →
      new.Frozen (Env.wfCtx (Γ.killSet Alpha) Ω))
    /- The hard heads of the replacement, in `Ξ`, for the kill side transported in `Ξ`. -/
    (hnewNoHard : old.NoHardPendingIn (Env.wfCtx (Γ.killSet Alpha) Ω) →
      new.NoHardPendingIn (Env.wfCtx (Γ.killSet Alpha) Ω))
    (hnewCovered : old.HardHeadLive (Env.wfCtx (Γ.killSet Alpha) Ω) →
      (∀ e c, old.childAt e = some c →
        c.HardCovered D Δ
          (Env.wfCtx (Γ.killSet Alpha) Ω)) →
      new.HardCovered D Δ
        (Env.wfCtx (Γ.killSet Alpha) Ω))
    (hnewKill : ¬ old.HardHeadLive (Env.wfCtx (Γ.killSet Alpha) Ω) →
      old.KillStepCovered D Δ
        (Env.wfCtx (Γ.killSet Alpha) Ω) →
      new.HardCovered D Δ
        (Env.wfCtx (Γ.killSet Alpha) Ω))
    (hvalid' : Env.AllValidLifetimes Γ Ω')
    (hend' : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r)
    (hnoVar : PathElem.var ∉ π.projs)
    (hpayloads : Call.varPayloads new = Call.varPayloads old) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.wfCtx (Γ.killSet Alpha) Ω') := by
  have hD := hinv.wellFormed.declsWf
  obtain ⟨hhidMem, hhw'⟩ := Env.HiddenWfEnd.reorgEnd_selfref_wfCtx (.single hstep) hinv.hiddenWf
  have hX := Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha
  have hX' : ∀ x ∈ Ω'.hidden, x ∉ (Γ.killSet Alpha).live :=
    fun x hx => hX x ((hhidMem x).1 hx)
  have hctx : Env.wfCtx (Γ.killSet Alpha) Ω' = Env.wfCtx (Γ.killSet Alpha) Ω :=
    Env.wfCtx_congr (ReorgEnd.hctx_eq (.single hstep))
  have hk0 := BC.LftCtx.killSet_empty (Env.wfCtx (Γ.killSet Alpha) Ω)
  have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ (Env.wfCtx (Γ.killSet Alpha) Ω).live :=
    fun x hx => (Env.wfCtx_live_iff _ _ x).2 (Or.inr hx)
  have hwfΞ : Env.WellFormed D Δ (Env.wfCtx (Γ.killSet Alpha) Ω) Ω true :=
    hinv.wellFormed.congr_wfCtx (Env.wfCtx_idem _ _).symm
      (TyVarCtx.WellFormed.wfCtx_of hX hinv.wellFormed.tyVarsWf)
  have hnewVal : new.AllValidLifetimes (Γ.extend Ω.hidden []) := by
    have h := hvalid'.read hwrite.read_written
    rwa [BC.LftCtx.extend_nil_congr Γ hhidMem] at h
  have hnewWf : ∀ {mode : Bool}, (true = true → mode = true) →
      old.WellFormed D Δ (Env.wfCtx (Γ.killSet Alpha) Ω)
        (Ω.alphaAt (Env.wfCtx (Γ.killSet Alpha) Ω) π) mode →
      new.WellFormed D Δ (Env.wfCtx (Γ.killSet Alpha) Ω)
        (Ω.alphaAt (Env.wfCtx (Γ.killSet Alpha) Ω) π) mode := by
    intro mode hm
    have hmt : mode = true := hm rfl
    subst hmt
    exact fun hwf => (htransform hwf).targetWf
  have htargetRootWf : ∀ {root target : Value},
      Ω.lookup π.pos = some root →
      Write root π.projs new target →
      target.WellFormed D Δ ((Env.wfCtx (Γ.killSet Alpha) Ω).killSet ∅) ∅ true := by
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
      (fun {_} hΓe => hback hΓe) (hinv.allValid (binder, root) (List.mem_of_getElem? hget)) (Value.AllValidLifetimes.hctx_iff.mpr hnewVal)
      (fun η h => by rw [hk0]; exact hliveΞ η (Env.mem_hidden_of_lookup hlook η h))).wellFormed
    · rw [hk0]
      exact hnewEndable
    · rw [hk0]
      exact hnewFrozen
  have hrootPres := hwrite.endWrite_rootPreserves
    (by rw [hk0]; exact hwfΞ) (by rw [hk0]; exact hnosb) hread
    (by rw [hk0]; exact htransform) htargetRootWf
    hstep.symbolicOrigin hstep.conditionalOrigin
    (by rw [hk0]; exact Env.wfCtx_idem _ _)
    (by rw [hk0]; exact Env.wfCtx_wfCtx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep)))
  rw [hk0] at hrootPres
  obtain ⟨hwf'Ξ, hnosb'⟩ := hrootPres
  have hwf' : Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true := by
    exact hwf'Ξ.congr_wfCtx
      ((Env.wfCtx_wfCtx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep))).trans hctx.symm)
      hinv.wellFormed.tyVarsWf
  have hpinLinks' : Env.PinnedLinks D Δ (Γ.killSet Alpha) Ω' := by
    have h := hwrite.endWrite_pinnedLinksAt
      (by rw [hk0]; exact hwfΞ) hread (by rw [hk0]; exact htransform) htargetRootWf
      (by rw [hk0]; exact Env.wfCtx_idem _ _) hwf'.borrowUnique (by rw [hk0]; exact hinv.pinnedLinks.at_wfCtx)
    rw [hk0, ← hctx] at h
    exact h.toPinnedLinks_wfCtx
  have hhidΩ : ∀ η ∈ Ω.hidden, η ∈ ((Env.wfCtx (Γ.killSet Alpha) Ω).killSet ∅).live := by
    rw [hk0]
    exact hliveΞ
  have hpres := hwrite.endWrite_preserves_transport_side
    (Γ := Env.wfCtx (Γ.killSet Alpha) Ω) (Alpha := ∅) (Γh := Env.wfCtx (Γ.killSet Alpha) Ω)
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
  have hall' : Env.EndableOrNoHard D Δ ((Env.wfCtx (Γ.killSet Alpha) Ω).killSet ∅)
      (Env.wfCtx (Γ.killSet Alpha) Ω) Ω' := fun {_} {_} hm => hpres.endable hm
  have hdrop'' : Env.AnonDroppable D Δ ((Env.wfCtx (Γ.killSet Alpha) Ω).killSet ∅) Ω' :=
    fun {_} {_} hm hb => hpres.anonDroppable hm hb
  rw [hk0] at hbw' hall' hdrop''
  have hendable' : Env.EndableOrNoHard D Δ (Γ.killSet Alpha)
      (Env.wfCtx (Γ.killSet Alpha) Ω') Ω' :=
    hinv.endableOrNoHard_lower hhidMem hctx hhw' hbw' hall'
  have hdrop' : Env.AnonDroppable D Δ (Env.wfCtx (Γ.killSet Alpha) Ω) Ω' := hdrop''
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

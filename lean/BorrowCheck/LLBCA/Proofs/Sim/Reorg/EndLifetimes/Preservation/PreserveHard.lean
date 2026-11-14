module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The kill side through `Ξ`

A `ReorgEnd` step decides deadness in `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`, where its callers state
its local facts. The relaxed endability `EndableOrNoHard` of the phase invariant is stated in
`kill(Γ, Α)`. The kill side of a step is therefore obtained by lifting the endability of the source
to `Ξ`, transporting it there with the step's local facts (`Preservation/Preserve.lean`), and
reading the result in the target's `Ξ`. -/

/-- **The endability of the phase invariant in `Ξ`**: the invariant states it there. -/
theorem Env.ReorgInvariant.endableOrNoHardΞ {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) :
    Env.EndableOrNoHard D Δ (Env.hctx (Γ.killSet Alpha) Ω)
      (Env.hctx (Γ.killSet Alpha) Ω) Ω :=
  hinv.endable

/-- One `ReorgEnd` step that rewrites a single value in place, deciding deadness in
    `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`: the local facts of the replacement are given in `Ξ`,
    the BC ending of the target in `kill(Γ, Α)`. -/
theorem Env.ReorgInvariant.preserve_end_write {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω))
    {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hstep : DirectReorgEnd D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω')
    (hcontained : Env.ContainedStep (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω')
    (htransform :
      old.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
          (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π) true →
      Value.EndTransform D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π) Ω.loanSet old new)
    /- The `ForgetSide`-guarded form of the forgettability transport (z15): the
       caller may assume that the write position's own index and the index `Α` at
       which forgettability is asked are reconciled. The unguarded form implies it. -/
    (hnewForget : ∀ {Γe : BC.LftCtx},
      EndFieldCtx ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅)
        ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅) Γe →
      ∀ {Α : BC.LftSet} {inside : Bool},
      ForgetSide (Env.hctx (Γ.killSet Alpha) Ω) ∅
          (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π) Α inside old →
      Forgettable D Δ Γe Α inside old →
      Forgettable D Δ Γe Α inside new)
    (hback : ∀ {Γe : BC.LftCtx},
      EndFieldCtx ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅)
        ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅) Γe →
      BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC)
    (hnewEndable :
      old.Endable D Δ (Env.hctx (Γ.killSet Alpha) Ω) →
      new.Endable D Δ (Env.hctx (Γ.killSet Alpha) Ω))
    (hnewFrozen :
      old.Frozen (Env.hctx (Γ.killSet Alpha) Ω) →
      new.Frozen (Env.hctx (Γ.killSet Alpha) Ω))
    /- The hard heads of the replacement, in `Ξ`, for the kill side transported in `Ξ`. -/
    (hnewNoHard : old.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω) →
      new.NoHardPendingIn (Env.hctx (Γ.killSet Alpha) Ω))
    (hnewCovered : old.HardHeadLive (Env.hctx (Γ.killSet Alpha) Ω) →
      (∀ e c, old.childAt e = some c → old.forgetSourceAt e = none →
        c.HardCovered D Δ
          (Env.hctx (Γ.killSet Alpha) Ω)) →
      new.HardCovered D Δ
        (Env.hctx (Γ.killSet Alpha) Ω))
    (hnewKill : ¬ old.HardHeadLive (Env.hctx (Γ.killSet Alpha) Ω) →
      old.KillStepCovered D Δ
        (Env.hctx (Γ.killSet Alpha) Ω) →
      new.HardCovered D Δ
        (Env.hctx (Γ.killSet Alpha) Ω))
    (hvalid' : Env.AllValidLifetimes Γ Ω')
    (hend' : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r)
    (hnoVar : PathElem.var ∉ π.projs)
    (hpayloads : Call.varPayloads new = Call.varPayloads old) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.killSet Alpha) Ω') := by
  have hD := hinv.wellFormed.declsWf
  obtain ⟨hhidMem, hhw'⟩ :=
    Env.HiddenWfEnd.directReorgEnd_selfref_hctx hstep hcontained hinv.hiddenWf
  have hX := Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha
  have hX' : ∀ x ∈ Ω'.hidden, x ∉ (Γ.killSet Alpha).live :=
    fun x hx => hX x ((hhidMem x).1 hx)
  have hctx : Env.hctx (Γ.killSet Alpha) Ω' = Env.hctx (Γ.killSet Alpha) Ω :=
    id (ReorgEnd.hctx_eq (.single hstep))
  have hk0 := BC.LftCtx.killSet_empty (Env.hctx (Γ.killSet Alpha) Ω)
  have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx (Γ.killSet Alpha) Ω).live :=
    fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx)
  have hwfΞ : Env.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω true :=
    hinv.wellFormed.congr_hctx (Env.hctx_idem _ _).symm
      (TyVarCtx.WellFormed.hctx_of_declsWf hinv.wellFormed.declsWf hX hinv.wellFormed.tyVarsWf)
  have hnewVal : new.AllValidLifetimes (Γ.extend Ω.hidden []) := by
    have h := hvalid'.read hwrite.read_written
    rwa [BC.LftCtx.extend_nil_congr Γ hhidMem] at h
  have hnewWf : ∀ {mode : Bool}, (true = true → mode = true) →
      old.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π) mode →
      new.WellFormed D Δ (Env.hctx (Γ.killSet Alpha) Ω)
        (Ω.alphaAt (Env.hctx (Γ.killSet Alpha) Ω) π) mode := by
    intro mode hm
    have hmt : mode = true := hm rfl
    subst hmt
    exact fun hwf => (htransform hwf).targetWf
  have htargetRootWf : ∀ {root target : Value},
      Ω.lookup π.pos = some root →
      Write root π.projs new target →
      target.WellFormed D Δ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅) ∅ true := by
    intro root target hlook hwriteValue
    /- At the root the environment-level descent index is the value-level one. -/
    simp only [Env.alphaAt, hlook] at hnewWf hnewForget
    obtain ⟨⟨binder, root₀⟩, hget, hvalue⟩ :=
      Option.map_eq_some_iff.mp hlook
    simp only at hvalue
    subst root₀
    have hrootWf : root.WellFormed D Δ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅) ∅ true := by
      rw [hk0]
      exact hinv.wellFormed.bindingsWf (binder, root) (List.mem_of_getElem? hget)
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
    (by rw [hk0]; exact Env.hctx_idem _ _)
    (by rw [hk0]; exact Env.hctx_hctx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep)))
  rw [hk0] at hrootPres
  obtain ⟨hwf'Ξ, hnosb'⟩ := hrootPres
  have hwf' : Env.WellFormed D Δ (Γ.killSet Alpha) Ω' true := by
    exact hwf'Ξ.congr_hctx
      ((Env.hctx_hctx_of_hctx_eq _ (ReorgEnd.hctx_eq (.single hstep))).trans hctx.symm)
      hinv.wellFormed.tyVarsWf
  have hpinLinks' : Env.PinnedLinks D Δ (Γ.killSet Alpha) Ω' := by
    have h := hwrite.endWrite_pinnedLinksAt
      (by rw [hk0]; exact hwfΞ) hread (by rw [hk0]; exact htransform) htargetRootWf
      (by rw [hk0]; exact Env.hctx_idem _ _) hwf'.borrowUnique (by rw [hk0]; exact hinv.pinnedLinks.at_hctx)
    rw [hk0, ← hctx] at h
    exact h.toPinnedLinks_hctx
  have hhidΩ : ∀ η ∈ Ω.hidden, η ∈ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅).live := by
    rw [hk0]
    exact hliveΞ
  have hpres := hwrite.endWrite_preserves_transport_side
    (Γ := Env.hctx (Γ.killSet Alpha) Ω) (Alpha := ∅) (Γh := Env.hctx (Γ.killSet Alpha) Ω)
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
  have hall' : Env.EndableOrNoHard D Δ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅)
      (Env.hctx (Γ.killSet Alpha) Ω) Ω' := fun {_} {_} hm => hpres.endable hm
  have hdrop'' : Env.AnonDroppable D Δ ((Env.hctx (Γ.killSet Alpha) Ω).killSet ∅) Ω' :=
    fun {_} {_} hm hb => hpres.anonDroppable hm hb
  rw [hk0] at hbw' hall' hdrop''
  have hendable' : Env.EndableOrNoHard D Δ (Env.hctx (Γ.killSet Alpha) Ω')
      (Env.hctx (Γ.killSet Alpha) Ω') Ω' :=
    Env.EndableOrNoHard.of_hctx_eq hctx hall'
  have hdrop' : Env.AnonDroppable D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω' := hdrop''
  rw [hctx]
  exact ⟨Env.ReorgInvariant.PreFlip.toReorgV
    (hvf := hinv.varFrozen.write_samePayloads hread hwrite hnoVar hpayloads) ⟨hinv.group, hendable',
    hvalid', ⟨Ω'.toBC, rfl, hend'⟩,
    hwf', by simp only [hctx]; exact hdrop',
    Env.CyclicResPairsUnderVar.envWrite_no_var hinv.cyclicResPairsUnderVar hinv.wellFormed hwf'
      hread hwrite hnoVar hpayloads,
    hstep.borrowDepAcyclic hinv.borrowDepAcyclic,
    hhw', hpinLinks', hstep.anchorsAcyclicW hinv.anchorsAcyclic⟩,
    hnosb'⟩

end BorrowCheck.LLBCA

end

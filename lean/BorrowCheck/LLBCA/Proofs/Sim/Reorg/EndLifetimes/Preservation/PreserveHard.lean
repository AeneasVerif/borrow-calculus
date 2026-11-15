module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.ReorgInvariant.preserve_end_write {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hstep : DirectReorgEnd D Δ (Γ.killSet Alpha) Ω Ω')
    (htransform :
      old.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) true →
      Value.EndTransform D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π)
        Ω.loanSet old new)
    /- The `ForgetSide`-guarded form of the forgettability transport (z15): the
       caller may assume that the write position's own index `Ω.alphaAt (Γ.killSet Alpha) π` and
       the index `Α` at which forgettability is asked are reconciled, which is
       what lets it move the replacement's well-formedness across with
       `Value.WellFormed.change_alpha`. The unguarded form implies it. -/
    (hnewForget : ∀ {Α : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt (Γ.killSet Alpha) π) Α inside old →
      Forgettable D Δ (Γ.killSet Alpha) Α inside old →
      Forgettable D Δ (Γ.killSet Alpha) Α inside new)
    (hback :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewEndable :
      old.Endable D Δ (Γ.killSet Alpha) →
      new.Endable D Δ (Γ.killSet Alpha))
    (hnewNoHard :
      old.NoHardPendingIn (Γ.killSet Alpha) →
      new.NoHardPendingIn (Γ.killSet Alpha))
    (hnewCovered :
      old.HardHeadLive (Γ.killSet Alpha) →
      (∀ e c, old.childAt e = some c → ¬ Value.UnkeptChild old e c →
        c.HardCovered D Δ (Γ.killSet Alpha)) →
      new.HardCovered D Δ (Γ.killSet Alpha))
    (hnewFrozen : Value.FrozenStep (Γ.killSet Alpha) old new)
    (hvalid' : Env.AllValidLifetimes Γ Ω')
    (hview' : Env.OuterFramesViewFrozen Γ Ω')
    (hkept' : Env.OuterFramesInitsKept Γ Ω')
    (hend' : BC.Env.EndLifetimes D (Γ.killSet Alpha) Ω'.toBC Ω'_r)
    (hcycles' : Env.OuterCycleTargetsUnkept Ω')
    (hnoVar : PathElem.var ∉ π.projs)
    (hpayloads : Call.varPayloads new = Call.varPayloads old)
    (hkept : Value.ListsKept old new) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hnewWf : ∀ {mode : Bool}, (true = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) mode →
      new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) mode := by
    intro mode hm
    have hmt : mode = true := hm rfl
    subst hmt
    exact fun hwf => (htransform hwf).targetWf
  have hnewVal : new.AllValidLifetimes Γ := hvalid'.read hwrite.read_written
  have hnewFree := hinv.hiddenListsWf.listsFree_killSet_of_kept Alpha hread hkept
  have hfree : ∀ p ∈ Ω.bindings, p.2.ListsFree (Γ.killSet Alpha).toLftCtx :=
    fun _ hp => (hinv.hiddenListsWf.listsFree_of_mem hp).killSet Alpha
  have hlocalPres :=
    hwrite.endWrite_preserves_transport_side hinv.wellFormed.declsWf
      hinv.wellFormed.bindingsWf
      hinv.endable
      hinv.anonDroppable
      hread hnewWf hnewForget hnewEndable hnewNoHard hnewCovered hnewFrozen hback
      hinv.allValid hnewVal hfree hnewFree
  have htargetRootWf : ∀ {root target : Value},
      Ω.lookup π.pos = some root →
      Write root π.projs new target →
      target.WellFormed D Δ (Γ.killSet Alpha) ∅ true := by
    intro root target hlook hwriteValue
    /- At the root the environment-level descent index is the value-level one. -/
    simp only [Env.alphaAt, hlook] at hnewWf hnewForget
    obtain ⟨⟨binder, root₀⟩, hget, hvalue⟩ :=
      Option.map_eq_some_iff.mp hlook
    simp only at hvalue
    subst root₀
    have hrootWf :=
      hinv.wellFormed.bindingsWf (binder, root)
        (List.mem_of_getElem? hget)
    exact (Value.endWrite_preserves_transport_side (hidden := true)
      hinv.wellFormed.declsWf
      hrootWf (fun hhidden => by simp at hhidden)
      (by
        cases hread with
        | base hlook' hreadValue =>
            have hrootEq :=
              Option.some.inj (hlook.symm.trans hlook')
            subst root
            exact hreadValue)
      hwriteValue (fun {mode} hm => hnewWf (fun _ => hm rfl)) hnewForget hnewEndable hnewFrozen
      hback (hinv.allValid (binder, root) (List.mem_of_getElem? hget)) hnewVal
      (hfree _ (List.mem_of_getElem? hget)) hnewFree).wellFormed
  obtain ⟨hwf', hnosb'⟩ :=
    hwrite.endWrite_rootPreserves
      hinv.wellFormed hnosb hread
      htransform htargetRootWf
      hstep.symbolicOrigin hstep.conditionalOrigin
  exact ⟨⟨hinv.hiddenLive, hinv.hiddenKillLive, hinv.group, hlocalPres.endable,
    hvalid', hview', hkept', ⟨Ω'.toBC, rfl, hend'⟩,
    hwf', hlocalPres.anonDroppable, hcycles',
    Env.CyclicResPairsUnderVar.envWrite_no_var hinv.cyclicResPairsUnderVar hinv.wellFormed hwf'
      hread hwrite hnoVar hpayloads,
    hstep.borrowDepAcyclic hinv.borrowDepAcyclic,
    ⟨hinv.hiddenListsWf.1, hinv.hiddenListsWf.2.write_kept hread hwrite hkept⟩,
    Env.CmlCoverSource.transfer_ghosts hinv.cmlSource hinv.wellFormed
      (hwrite.endWrite_cmlGhostsFrom hinv.wellFormed hread htransform htargetRootWf)⟩,
    hnosb'⟩

end BorrowCheck.LLBCA

end

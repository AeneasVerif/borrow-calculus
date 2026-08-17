import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PreserveSimple

namespace BorrowCheck.LLBCA

theorem Env.ReorgInvariant.preserve_end_write {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hnosb : Ω.NoHardShrBorrow Alpha)
    {π : BC.Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (htransform :
      Value.EndTransform D Δ (Γ.killSet Alpha)
        Ω.loanSet old new)
    (hnewEndable : ∀ hidden,
      old.Endable D Δ Γ Alpha hidden →
      new.Endable D Δ Γ Alpha hidden)
    (hnewFrozen :
      old.Frozen (Γ.killSet Alpha) →
      new.Frozen (Γ.killSet Alpha))
    (hvalid' : Env.AllValidLifetimes Γ Ω')
    (hend' : BC.Env.EndLifetimes D Alpha Ω'.toBC Ω'_r) :
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω' ∧
      Ω'.NoHardShrBorrow Alpha := by
  have hlocalPres :=
    hwrite.endWrite_preserves hinv.2.2.2.2.2.1.declsWf
      hinv.2.2.2.2.2.1.bindingsWf
      hinv.2.2.1
      hinv.2.2.2.2.2.2.1
      hread htransform.targetWf
      hnewEndable
      hnewFrozen
      htransform.subtypeBack
  have htargetRootWf : ∀ {root target : Value},
      Ω.lookup π.pos = some root →
      Write root π.projs new target →
      target.WellFormed D Δ (Γ.killSet Alpha) := by
    intro root target hlook hwriteValue
    have hrootWf :=
      hinv.2.2.2.2.2.1.wellFormed_read
        (EnvRead.base (π := ⟨π.pos, []⟩)
          hlook (.base rfl rfl))
    obtain ⟨hidden, hrootEndable⟩ :=
      hinv.2.2.1.read
        (EnvRead.base (π := ⟨π.pos, []⟩)
          hlook (.base rfl rfl))
    exact (Value.endWrite_preserves hinv.2.2.2.2.2.1.declsWf
      hrootWf hrootEndable
      (by
        cases hread with
        | base hlook' hreadValue =>
            have hrootEq :=
              Option.some.inj (hlook.symm.trans hlook')
            subst root
            exact hreadValue)
      hwriteValue htransform.targetWf
      hnewEndable
      hnewFrozen
      htransform.subtypeBack).wellFormed
  obtain ⟨binder, source, target, hroot⟩ :=
    hwrite.rootEndTransform
      hinv.2.2.2.2.2.1.declsWf hinv.2.2.2.2.2.1 hread
      htransform htargetRootWf
  have hwf' :=
    hroot.wellFormed hinv.2.2.2.2.2.1.declsWf
      hinv.2.2.2.2.2.1 hinv.2.2.2.1 hnosb
  have hacyc' :=
    hroot.borrowAcyclic
      hinv.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2
  have hnosb' : Ω'.NoHardShrBorrow Alpha :=
    Env.RootEndTransform.noHardShrBorrow
      (Alpha := Alpha) hroot hnosb
  exact ⟨⟨hinv.1, hinv.2.1, hlocalPres.endable,
    hvalid', ⟨Ω'.toBC, rfl, hend'⟩,
    hwf', hlocalPres.anonDroppable, hacyc'⟩,
    hnosb'⟩

end BorrowCheck.LLBCA

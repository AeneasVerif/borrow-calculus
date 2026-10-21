module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.SourceDepth
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicAccessPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC

/-- Proof evidence for zero-projection traversal: shared decreases (in `⊢_G ≤ˢ`),
    pending-current entries, or the actual branch of a conditional.
    Intermediate coherence is supplied by actual reads. Conditional entries
    cannot occur when the source has a defined constructor depth. -/
inductive SharedCorePrefix (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) : Value → Value → Prop where
  | refl {source target : Value} : target = source → SharedCorePrefix D Δ Γ G source target
  | shared {source target middle : Value} :
      LLBCA.SharedSubtypeMixed D Δ Γ G .circ middle source →
      middle.WellFormedL D Δ.toBC → middle.AllValidLifetimes Γ.toLftCtx →
      LLBCA.AccessCoherentMixed D Δ Γ G middle →
      SharedCorePrefix D Δ Γ G middle target → SharedCorePrefix D Δ Γ G source target
  | current {source target : Value} {a b : Lifetime} {p c f : Value} :
      source = .resLoan (some a) p c (some b) f →
      SharedCorePrefix D Δ Γ G c target → SharedCorePrefix D Δ Γ G source target
  | conditional {source target child other : Value} {s : SymbolId} {b : Bool} :
      source = (if b then .ifThenElse s child other else .ifThenElse s other child) →
      SharedCorePrefix D Δ Γ G child target → SharedCorePrefix D Δ Γ G source target

theorem SharedCorePrefix.depth_le
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {source target : Value} {n : Nat}
    (hp : SharedCorePrefix D Δ Γ G source target)
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ.toBC)
    (hl : source.AllValidLifetimes Γ.toLftCtx) (hc : LLBCA.AccessCoherentMixed D Δ Γ G source)
    (hd : source.sourceDepth = some n) (hcl : source.Closed := by lcv_close) :
    ∃ m, target.sourceDepth = some m ∧ m ≤ n := by
  induction hp generalizing n with
  | refl he =>
      subst he
      exact ⟨n, hd, Nat.le_refl n⟩
  | shared hs hmw hml hmc hp ih =>
      have hmcl := (hs.closed_iff hD).mpr hcl
      have hmd := hs.sourceDepth hD hmw hml hl hmc hd hmcl
      exact ih hmw hml hmc hmd hmcl
  | current he hp ih =>
      subst he
      simp only [Value.sourceDepth] at hd
      obtain ⟨k, hk, hkn⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨m, hm, hmk⟩ := ih (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.1
        hl.unfoldStep.2.2.2.1 (hc.resLoan_current (β := some _) hl) hk hcl.2.2.1
      exact ⟨m, hm, by omega⟩
  | @conditional source target child other s b he hp ih =>
      subst source
      cases b with
      | false => cases hd
      | true => cases hd

theorem SharedCorePrefix.toShared_of_equal_depth
    {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {source target : Value} {n : Nat}
    (hp : SharedCorePrefix D Δ Γ G source target)
    (hD : D.WellFormed) (hw : source.WellFormedL D Δ.toBC)
    (hl : source.AllValidLifetimes Γ.toLftCtx) (hc : LLBCA.AccessCoherentMixed D Δ Γ G source)
    (hds : source.sourceDepth = some n) (hdt : target.sourceDepth = some n)
    (hcl : source.Closed := by lcv_close) :
    LLBCA.SharedSubtypeMixed D Δ Γ G .circ target source := by
  induction hp generalizing n with
  | refl he => exact .refl he
  | shared hs hmw hml hmc hp ih =>
      have hmcl := (hs.closed_iff hD).mpr hcl
      have hmd := hs.sourceDepth hD hmw hml hl hmc hds hmcl
      exact .transRule (ih hmw hml hmc hmd hdt hmcl) hs
  | current he hp ih =>
      subst he
      simp only [Value.sourceDepth] at hds
      obtain ⟨k, hk, hkn⟩ := Option.map_eq_some_iff.mp hds
      obtain ⟨m, hm, hmk⟩ := hp.depth_le hD
        (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.1 hl.unfoldStep.2.2.2.1
        (hc.resLoan_current (β := some _) hl) hk hcl.2.2.1
      have heq := Option.some.inj (hm.symm.trans hdt)
      omega
  | @conditional source target child other s b he hp ih =>
      subst source
      cases b with
      | false => cases hds
      | true => cases hds

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

theorem EnvRead.sharedCore_facts
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env} {pre : Path} {v : Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) :
    (v.sharedCore D).WellFormedL D Δ.toBC ∧ (v.sharedCore D).AllValidLifetimes Γ ∧
      AccessCoherentMixed D Δ Γ Γ.ghosts (v.sharedCore D) := by
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hc := v.sharedCore_shared D Δ Γ hw
  exact ⟨hc.wellFormed hwf.declsWf hw, Value.sharedCore_allLive (hwf.allLive_of_envRead hr),
    hwf.accessCoherentGhost hacyc hr hc⟩

theorem EnvRead.sharedCore_closed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env} {pre : Path} {v : Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω pre v) :
    (v.sharedCore D).Closed :=
  ((Env.wellFormed_read_at hwf.bindingsWf hr).weak hwf.declsWf).sharedCore_closed

end BorrowCheck.LLBCA

end

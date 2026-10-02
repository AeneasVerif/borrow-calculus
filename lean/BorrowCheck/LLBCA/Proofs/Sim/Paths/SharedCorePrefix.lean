module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.SourceDepth
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicAccessPreparation

@[expose] public section

namespace BorrowCheck.BC

/-- Proof evidence for zero-projection traversal: shared decreases,
    pending-current entries, or the actual branch of a conditional.
    Intermediate coherence is supplied by actual reads. Conditional entries
    cannot occur when the source has a defined constructor depth. -/
inductive SharedCorePrefix (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Value → Prop where
  | refl {source target : Value} : target = source → SharedCorePrefix D Δ Γ source target
  | shared {source target middle : Value} :
      SharedSubtype D Δ Γ middle source →
      middle.WellFormed D Δ → middle.AllValidLifetimes Γ → AccessCoherent D Δ Γ middle →
      SharedCorePrefix D Δ Γ middle target → SharedCorePrefix D Δ Γ source target
  | current {source target : Value} {a b : Lifetime} {p c f : Value} :
      source = .resLoan (some a) p c (some b) f →
      SharedCorePrefix D Δ Γ c target → SharedCorePrefix D Δ Γ source target
  | conditional {source target child other : Value} {s : SymbolId} {b : Bool} :
      source = (if b then .ifThenElse s child other else .ifThenElse s other child) →
      SharedCorePrefix D Δ Γ child target → SharedCorePrefix D Δ Γ source target

theorem SharedCorePrefix.depth_le
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {n : Nat}
    (hp : SharedCorePrefix D Δ Γ source target)
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hl : source.AllValidLifetimes Γ) (hc : AccessCoherent D Δ Γ source)
    (hd : source.sourceDepth = some n) :
    ∃ m, target.sourceDepth = some m ∧ m ≤ n := by
  induction hp generalizing n with
  | refl he =>
      subst he
      exact ⟨n, hd, Nat.le_refl n⟩
  | shared hs hmw hml hmc hp ih =>
      have hmd := hs.sourceDepth hD hmw hml hl hmc hd
      exact ih hmw hml hmc hmd
  | current he hp ih =>
      subst he
      simp only [Value.sourceDepth] at hd
      obtain ⟨k, hk, hkn⟩ := Option.map_eq_some_iff.mp hd
      obtain ⟨m, hm, hmk⟩ := ih (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1
        hl.2.2.2.1 (hc.resLoan_current hl) hk
      exact ⟨m, hm, by omega⟩
  | @conditional source target child other s b he hp ih =>
      subst source
      cases b with
      | false => cases hd
      | true => cases hd

theorem SharedCorePrefix.toShared_of_equal_depth
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {n : Nat}
    (hp : SharedCorePrefix D Δ Γ source target)
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hl : source.AllValidLifetimes Γ) (hc : AccessCoherent D Δ Γ source)
    (hds : source.sourceDepth = some n) (hdt : target.sourceDepth = some n) :
    SharedSubtype D Δ Γ target source := by
  induction hp generalizing n with
  | refl he => exact .refl he
  | shared hs hmw hml hmc hp ih =>
      have hmd := hs.sourceDepth hD hmw hml hl hmc hds
      exact .transRule (ih hmw hml hmc hmd hdt) hs
  | current he hp ih =>
      subst he
      simp only [Value.sourceDepth] at hds
      obtain ⟨k, hk, hkn⟩ := Option.map_eq_some_iff.mp hds
      obtain ⟨m, hm, hmk⟩ := hp.depth_le hD
        (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1 hl.2.2.2.1 (hc.resLoan_current hl) hk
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {pre : Path} {v : Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) :
    v.sharedCore.WellFormed D Δ.toBC ∧ v.sharedCore.AllValidLifetimes Γ ∧
      BC.AccessCoherent D Δ.toBC Γ v.sharedCore := by
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hc := v.sharedCore_shared D Δ Γ hw
  exact ⟨hc.wellFormed hwf.declsWf hw, Value.sharedCore_allLive (hwf.allLive_of_envRead hr),
    hwf.accessCoherent hacyc hr hc⟩

theorem PlaceEval.sharedCorePrefix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = [])
    (hr : EnvRead Ω pre v) :
    BC.SharedCorePrefix D Δ.toBC Γ v.sharedCore out.sharedCore := by
  induction hp with
  | @ifThenElse pre endPath source child out s b other P k hv hp ih =>
      subst hv
      have hread := hr.append (.ifThenElse rfl rfl (.base rfl rfl))
      have hprefix := ih hP hread
      simp only [Value.sharedCore]
      exact .conditional (s := s) (b := b) (other := other) rfl hprefix
  | base hQ hv =>
      subst hv
      exact .refl rfl
  | derefBox hv hQ hp ih | derefMutBorrow hv hQ hk hp ih
  | derefMutBorrowDerefCapa hv hQ hk hle hp ih
  | fieldTuple hv hi hQ hp ih | fieldAdt hv hi hQ hp ih
  | cyclicResBorrow hv hQ hk hl hp ih => cases hP; cases hQ
  | derefShrBorrow hv hl hQ hk hp ih => cases hP
  | enterDeadMutBorrow hv hk hp ih =>
      subst hv
      simpa only [Value.sharedCore] using
        ih hP (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
  | enterDeadShrBorrow hv hk hp ih =>
      subst hv
      simpa only [Value.sharedCore] using
        ih hP (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
  | enterSharedLoan hv hk hp ih =>
      subst hv
      simpa only [Value.sharedCore] using
        ih hP (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
  | enterVirtualMutLoan hv hk hp ih =>
      subst hv
      simpa only [Value.sharedCore] using
        ih hP (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl)))
  | enterFakeMutLoan hv hp ih =>
      subst hv
      simpa only [Value.sharedCore] using
        ih hP (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
  | enterVirtualBottom hv hp ih =>
      subst hv
      simpa only [Value.sharedCore] using
        ih hP (hr.append (.bot rfl rfl (.base rfl rfl)))
  | enterActivatedResLoan hv hp ih =>
      subst hv
      simpa only [Value.sharedCore] using
        ih hP (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
  | enterActivatedResBorrow hv hp ih =>
      subst hv
      simpa only [Value.sharedCore] using
        ih hP (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
  | enterReservedLoan hv hk hp ih =>
      subst hv
      simp only [Value.sharedCore]
      exact .current rfl (ih hP (hr.append (.resLoan rfl rfl (.base rfl rfl))))
  | cyclicMutLoan hv hborrow hp ih =>
      subst hv
      have hread := hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hchild := Env.wellFormed_read_at hwf.bindingsWf hread
      have hb := hwf.toWellFormed.cml_payload_view hwf.declsWf hr hborrow List.mem_cons_self
      obtain ⟨hcw, hcl, hcc⟩ := hread.sharedCore_facts hwf hacyc
      simp only [Value.sharedCore]
      exact .shared (.transRule (Value.sharedCore_toBC hwf.declsWf hchild) hb)
        hcw hcl hcc (ih hP hread)

theorem PlaceEval.sharedCore_observation_forward
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa} {base target : BC.Value} {n : Nat}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = []) (hr : EnvRead Ω pre v)
    (hlb : base.AllValidLifetimes Γ) (hd : base.sourceDepth = some n)
    (hsbase : SharedSubtypeVT D Δ Γ v base) (htbase : SharedSubtypeVT D Δ Γ out base)
    (hs : SharedSubtypeVT D Δ Γ v target) :
    SharedSubtypeVT D Δ Γ out target := by
  obtain ⟨ρ, hout⟩ := hp.envRead_output hr
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hwo := Env.wellFormed_read_at hwf.bindingsWf hout
  obtain ⟨hsw, hsl, hsc⟩ := hr.sharedCore_facts hwf hacyc
  obtain ⟨htw, htl, htc⟩ := hout.sharedCore_facts hwf hacyc
  have hsource := (hsbase.sharedCore hwf.declsWf hw (.refl _)).sourceDepth
    hwf.declsWf hsw hsl hlb hsc hd
  have htarget := (htbase.sharedCore hwf.declsWf hwo (.refl _)).sourceDepth
    hwf.declsWf htw htl hlb htc hd
  have hprefix := hp.sharedCorePrefix hwf hacyc hP hr
  have hbound := hprefix.toShared_of_equal_depth hwf.declsWf hsw hsl hsc hsource htarget
  exact (out.sharedCore_shared D Δ Γ hwo).trans hwf.declsWf hwo
    (.transRule hbound (hs.sharedCore hwf.declsWf hw (.refl _)))

end BorrowCheck.LLBCA

end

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

theorem PlaceEval.sharedCorePrefix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = [])
    (hr : EnvRead Ω pre v) :
    BC.SharedCorePrefix D Δ Γ Γ.ghosts (v.sharedCore D) (out.sharedCore D) := by
  induction hp with
  | @ifThenElse pre endPath source child out s b pin other P k hv hp ih =>
      subst hv
      have hread := hr.append (.ifThenElse rfl rfl (.base rfl rfl))
      have hprefix := ih hP hread
      simp only [Value.sharedCore]
      exact .conditional (s := s) (b := b) (other := pin) rfl hprefix
  | base hQ hv =>
      subst hv
      exact .refl rfl
  | derefBox hv hQ hp ih | derefMutBorrow hv hQ hk hp ih
  | derefMutBorrowDerefCapa hv hQ hk hle hp ih
  | fieldTuple hv hi hQ hp ih | fieldAdt hv hi hQ hp ih
  | cyclicResBorrow hv hQ hk hl hp ih => cases hP; cases hQ
  | derefShrBorrow hv hl hk hp ih => cases hP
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
  | @cyclicMutLoan π₀ π_b π' v₀ v_c v' vis ℓ Α_c α β τ_p_0 τ_p τ_bc_0 τ_bc τ_f τ_seq P' k' hv hborrow hp ih =>
      subst hv
      have hread := hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hchild := Env.wellFormed_read_at hwf.bindingsWf hread
      have hb := hwf.toWellFormed.cml_payload_view hwf.declsWf hr hborrow List.mem_cons_self
      obtain ⟨hcw, hcl, hcc⟩ := hread.sharedCore_facts hwf hacyc
      simp only [Value.sharedCore]
      exact .shared (.transRule (Value.sharedCore_toBC hwf.declsWf hchild) hb.pkill)
        hcw hcl hcc (ih hP hread)

/-- The shared core has the source depth of every all-valid shared view of a
    well-formed, all-valid value. -/
theorem SharedSubtypeVT.sharedCore_sourceDepth
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} (hD : D.WellFormed)
    (v : Value) {τ : BC.Value} {n : Nat} {Α : BC.LftSet} {allow : Bool}
    (hs : SharedSubtypeVT D Δ Γ v τ) (hw : v.WellFormed D Δ Γ Α allow)
    (hvl : v.AllValidLifetimes Γ) (hco : AccessCoherentMixed D Δ Γ Γ.ghosts (v.sharedCore D))
    (htl : τ.AllValidLifetimes Γ) (hd : τ.sourceDepth = some n) :
    (v.sharedCore D).sourceDepth = some n :=
  (hs.toSharedCore hD hw).sourceDepth hD
    ((v.sharedCore_shared D Δ Γ hw).wellFormed hD hw)
    (Value.sharedCore_allLive hvl) htl hco hd (hw.weak hD).sharedCore_closed

private theorem EnvRead.sharedCore_sourceDepth
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env} {pre : Path} {v : Value}
    {τ : BC.Value} {n : Nat}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hs : SharedSubtypeVT D Δ Γ v τ)
    (htl : τ.AllValidLifetimes Γ) (hd : τ.sourceDepth = some n) :
    (v.sharedCore D).sourceDepth = some n :=
  hs.sharedCore_sourceDepth hwf.declsWf v (Env.wellFormed_read_at hwf.bindingsWf hr)
    (hwf.allLive_of_envRead hr) (hr.sharedCore_facts hwf hacyc).2.2 htl hd

/-- Shared views move forward along a zero-projection continuation whose
    endpoints share a view of defined source depth: such a continuation only
    crosses transparent wrappers and cyclic loans, never a conditional or the
    current of a live reservation. -/
theorem PlaceEval.sharedCore_observation_forward
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa} {base target : BC.Value} {n : Nat}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = []) (hr : EnvRead Ω pre v)
    (hlb : base.AllValidLifetimes Γ) (hd : base.sourceDepth = some n)
    (hsbase : SharedSubtypeVT D Δ Γ v base) (htbase : SharedSubtypeVT D Δ Γ out base)
    (hs : SharedSubtypeVT D Δ Γ v target) :
    SharedSubtypeVT D Δ Γ out target := by
  have hD := hwf.declsWf
  have hout := hr.sharedCore_sourceDepth hwf hacyc hsbase hlb hd
  induction hp with
  | @ifThenElse pre endPath source child out s b pin other P k hv hp ih =>
      subst hv
      cases b with
      | false => simp only [Value.sharedCore, Bool.false_eq_true, if_false,
          BC.Value.sourceDepth, reduceCtorEq] at hout
      | true => simp only [Value.sharedCore, if_true, BC.Value.sourceDepth,
          reduceCtorEq] at hout
  | base hQ hv =>
      subst hv
      exact hs
  | derefBox hv hQ hp ih | derefMutBorrow hv hQ hk hp ih
  | derefMutBorrowDerefCapa hv hQ hk hle hp ih
  | fieldTuple hv hi hQ hp ih | fieldAdt hv hi hQ hp ih
  | cyclicResBorrow hv hQ hk hl hp ih => cases hP; cases hQ
  | derefShrBorrow hv hl hk hp ih => cases hP
  | enterSharedLoan hv hk hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr
      exact ih hP (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hD rfl hw) htbase (hs.coreChild_skip hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterVirtualMutLoan hv hk hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr
      exact ih hP (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hD rfl hw) htbase (hs.coreChild_skip hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterFakeMutLoan hv hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr
      exact ih hP (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hD rfl hw) htbase (hs.coreChild_skip hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterVirtualBottom hv hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr
      exact ih hP (hr.append (.bot rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hD rfl hw) htbase (hs.coreChild_skip hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterActivatedResLoan hv hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr
      exact ih hP (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hD rfl hw) htbase (hs.coreChild_skip hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterActivatedResBorrow hv hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr
      exact ih hP (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hD rfl hw) htbase (hs.coreChild_skip hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterReservedLoan hv hk hp ih =>
      subst hv
      have hread := hr.append (.resLoan rfl rfl (.base rfl rfl))
      obtain ⟨hcw, hcl, hcc⟩ := hread.sharedCore_facts hwf hacyc
      have hprefix := hp.sharedCorePrefix hwf hacyc hP hread
      simp only [Value.sharedCore, BC.Value.sourceDepth] at hout
      obtain ⟨m, hm, hmn⟩ := Option.map_eq_some_iff.mp hout
      obtain ⟨m', hm', hle⟩ := hprefix.depth_le hD hcw hcl hcc hm (hread.sharedCore_closed hwf)
      have hfinal := (EnvRead.sharedCore_sourceDepth hwf hacyc
        (hp.envRead_output hread).choose_spec htbase hlb hd)
      rw [hm'] at hfinal
      cases hfinal
      omega
  | @cyclicMutLoan π₀ π_b π' v₀ v_c v' vis ℓ Α_c α β τ_p_0 τ_p τ_bc_0 τ_bc τ_f τ_seq P' k' hv hborrow hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr
      have hread := hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hchild := Env.wellFormed_read_at hwf.bindingsWf hread
      have hb := hwf.toWellFormed.cml_payload_view hD hr hborrow List.mem_cons_self
      have forward : ∀ {σ : BC.Value},
          SharedSubtypeVT D Δ Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq) σ →
          SharedSubtypeVT D Δ Γ v_c σ := by
        intro σ hσ
        have hκ := hσ.toSharedCore hD hw
        simp only [Value.sharedCore] at hκ
        /- PN-TODO(RC-18-sharedcore): the shared core comparison `hκ` is produced at `∘`
           (`toSharedCore`), while RC-18 reads the payload's views at `±Γ`, so `transGhost`
           needs `hκ` at `±Γ`. -/
        exact (hchild.shared_toBC hD).transGhost hD hchild (.transRule hb sorry)
      exact ih hP hread (forward hsbase) htbase (forward hs)
        (hread.sharedCore_sourceDepth hwf hacyc (forward hsbase) hlb hd)

end BorrowCheck.LLBCA

end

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

/-- Resolution keeps a defined source depth: the depth is read off loan and
    constructor heads, which resolution preserves. -/
theorem SymbolFacts.sourceDepth_resolve (S : SymbolFacts) :
    ∀ {τ : BC.Value} {n : Nat}, τ.sourceDepth = some n → (S.resolve τ).sourceDepth = some n
  | .mutLoan α c, n, h => by
      cases α with
      | none =>
          simp only [BC.Value.sourceDepth, SymbolFacts.resolve] at h ⊢
          exact SymbolFacts.sourceDepth_resolve S h
      | some a => simp [BC.Value.sourceDepth] at h
  | .shrLoan α c, n, h => by
      simp only [BC.Value.sourceDepth, SymbolFacts.resolve] at h ⊢
      exact SymbolFacts.sourceDepth_resolve S h
  | .resLoan a p c b f, n, h => by
      cases b with
      | none =>
          simp only [BC.Value.sourceDepth, SymbolFacts.resolve] at h ⊢
          exact SymbolFacts.sourceDepth_resolve S h
      | some b =>
          cases a with
          | none => simp [BC.Value.sourceDepth] at h
          | some a =>
              simp only [BC.Value.sourceDepth, SymbolFacts.resolve] at h ⊢
              obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
              rw [SymbolFacts.sourceDepth_resolve S hk]
              rfl
  | .mutBorrow a p c, n, h => by
      cases a with
      | none => simp [BC.Value.sourceDepth] at h
      | some a =>
          simp only [BC.Value.sourceDepth, SymbolFacts.resolve] at h ⊢
          exact h
  | .shrBorrow a c, n, h => by
      cases a with
      | none => simp [BC.Value.sourceDepth] at h
      | some a =>
          simp only [BC.Value.sourceDepth, SymbolFacts.resolve] at h ⊢
          exact h
  | .resBorrow a p b f, n, h => by
      cases b with
      | none => simp [BC.Value.sourceDepth] at h
      | some b =>
          simp only [BC.Value.sourceDepth, SymbolFacts.resolve] at h ⊢
          exact h
  | .box c, n, h => by
      simp only [BC.Value.sourceDepth, SymbolFacts.resolve] at h ⊢
      exact h
  | .tuple cs, n, h => by
      simp only [BC.Value.sourceDepth, SymbolFacts.resolve] at h ⊢
      exact h
  | .adt T αs τs, n, h => by
      simp only [BC.Value.sourceDepth, SymbolFacts.resolve] at h ⊢
      exact h
  | .cons T k τs υs, n, h => by
      simp only [BC.Value.sourceDepth, SymbolFacts.resolve] at h ⊢
      exact h
  | .lit τ, n, h => by simp [BC.Value.sourceDepth] at h
  | .var a, n, h => by simp [BC.Value.sourceDepth] at h
  | .bot τ, n, h => by simp [BC.Value.sourceDepth] at h
  | .symbolic s τ, n, h => by simp [BC.Value.sourceDepth] at h
  | .ifThenElse s τ₀ τ₁, n, h => by simp [BC.Value.sourceDepth] at h

/-- The resolved shared core of a live stored value is well formed, has valid
    lifetimes and is access coherent. -/
theorem EnvRead.sharedCore_facts
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {pre : Path} {v : Value}
    (hwf : Env.WellFormedAndLive D Δ Γ S Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) :
    (S.resolve v.sharedCore).WellFormed D Δ.toBC ∧
      (S.resolve v.sharedCore).AllValidLifetimes Γ ∧
      BC.AccessCoherent D Δ.toBC Γ (S.resolve v.sharedCore) := by
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hc := v.sharedCore_shared D Δ Γ hwf.declsWf hw
  have hrc := hc.resolve_target hwf.declsWf hw (hwf.guardsKnown hr)
  exact ⟨S.wellFormed_resolve hwf.declsWf (hc.wellFormed hwf.declsWf hw),
    S.allValidLifetimes_resolve (Value.sharedCore_allLive (hwf.allLive_of_envRead hr)),
    hwf.accessCoherent hacyc hr hrc⟩

/-- Zero-projection traversal relates the resolved shared cores of the source
    and the output. A conditional is entered only along its known branch, so
    its resolved core is the resolved core of that branch. -/
theorem PlaceEval.sharedCorePrefix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hwf : Env.WellFormedAndLive D Δ Γ S Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = [])
    (hr : EnvRead Ω pre v) :
    BC.SharedCorePrefix D Δ.toBC Γ (S.resolve v.sharedCore) (S.resolve out.sharedCore) := by
  induction hp with
  | @ifThenElse pre endPath source child out s b other P k hv hp ih =>
      subst hv
      have hread := hr.append (.ifThenElse rfl rfl (.base rfl rfl))
      have hguard : S.guard s = some b := Value.GuardsKnown.head (hwf.guardsKnown hr)
      have hprefix := ih hP hread
      cases b with
      | false =>
          simpa only [Value.sharedCore, Bool.false_eq_true, ↓reduceIte, SymbolFacts.resolve,
            hguard] using hprefix
      | true =>
          simpa only [Value.sharedCore, ↓reduceIte, SymbolFacts.resolve, hguard] using hprefix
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
      simp only [Value.sharedCore, SymbolFacts.resolve]
      exact .current rfl (ih hP (hr.append (.resLoan rfl rfl (.base rfl rfl))))
  | cyclicMutLoan hv hborrow hp ih =>
      subst hv
      have hread := hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hchild := Env.wellFormed_read_at hwf.bindingsWf hread
      have hb := hwf.toWellFormed.cml_payload_view hwf.declsWf hr hborrow List.mem_cons_self
      obtain ⟨hcw, hcl, hcc⟩ := hread.sharedCore_facts hwf hacyc
      simp only [Value.sharedCore]
      exact .shared (.transRule (Value.sharedCore_toBC hwf.declsWf hchild)
          (ResolvedSharedSubtype.of_sharedSubtype hwf.declsWf S hb hchild.toBC))
        hcw hcl hcc (ih hP hread)

theorem PlaceEval.sharedCore_observation_forward
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa} {base target : BC.Value} {n : Nat}
    (hwf : Env.WellFormedAndLive D Δ Γ S Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = []) (hr : EnvRead Ω pre v)
    (hlb : base.AllValidLifetimes Γ) (hd : base.sourceDepth = some n)
    (hsbase : SharedSubtypeVT D Δ Γ S v base) (htbase : SharedSubtypeVT D Δ Γ S out base)
    (hs : SharedSubtypeVT D Δ Γ S v target) :
    SharedSubtypeVT D Δ Γ S out target := by
  obtain ⟨ρ, hout⟩ := hp.envRead_output hr
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  have hwo := Env.wellFormed_read_at hwf.bindingsWf hout
  obtain ⟨hsw, hsl, hsc⟩ := hr.sharedCore_facts hwf hacyc
  obtain ⟨htw, htl, htc⟩ := hout.sharedCore_facts hwf hacyc
  have hlb' := S.allValidLifetimes_resolve hlb
  have hd' := S.sourceDepth_resolve hd
  have hsource := (hsbase.sharedCore hwf.declsWf hw (.refl _)).sourceDepth
    hwf.declsWf hsw hsl hlb' hsc hd'
  have htarget := (htbase.sharedCore hwf.declsWf hwo (.refl _)).sourceDepth
    hwf.declsWf htw htl hlb' htc hd'
  have hprefix := hp.sharedCorePrefix hwf hacyc hP hr
  have hbound := hprefix.toShared_of_equal_depth hwf.declsWf hsw hsl hsc hsource htarget
  have hcoreTarget : ResolvedSharedSubtype D Δ.toBC Γ S out.sharedCore target :=
    BC.SharedSubtype.transRule hbound (hs.sharedCore hwf.declsWf hw (.refl _))
  exact SharedSubtypeVT.trans_resolved hwf.declsWf hwo (hwf.guardsKnown hout)
    (out.sharedCore_shared D Δ Γ hwf.declsWf hwo) hcoreTarget (hs.wellFormed hwf.declsWf hw)

end BorrowCheck.LLBCA

end

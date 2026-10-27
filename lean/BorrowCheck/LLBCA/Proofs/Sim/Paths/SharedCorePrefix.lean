module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.SourceDepth
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicAccessPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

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
      have hh := Value.WellFormed.resLoan_iff.mp hw
      obtain ⟨m, hm, hmk⟩ := ih hh.2.2.2.1
        hl.unfoldStep.2.2.2.1 (hc.resLoan_current (β := some _) hl) hk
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
      have hh := Value.WellFormed.resLoan_iff.mp hw
      obtain ⟨m, hm, hmk⟩ := hp.depth_le hD hh.2.2.2.1 hl.unfoldStep.2.2.2.1
        (hc.resLoan_current (β := some _) hl) hk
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {pre : Path} {v : Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) :
    (v.sharedCore D).WellFormed D Δ.toBC ∧ (v.sharedCore D).AllValidLifetimes Γ ∧
      BC.AccessCoherent D Δ.toBC Γ (v.sharedCore D) := by
  have hD := hwf.declsWf
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr hD
  have hc := v.sharedCore_shared D Δ Γ hw BC.ExtSubtypeMode.isShared_sharedStrict
  exact ⟨(hw.weak hD).sharedCore_wf hD, Value.sharedCore_allLive (hwf.allLive_of_envRead hr),
    hwf.accessCoherent hacyc (ExtModeLive.sharedStrict _) hr hc⟩

theorem EnvRead.sharedCore_closed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {pre : Path} {v : Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hr : EnvRead Ω pre v) :
    (v.sharedCore D).Closed :=
  ((Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf).weak hwf.declsWf).sharedCore_closed

theorem PlaceEval.sharedCorePrefix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = [])
    (hr : EnvRead Ω pre v) :
    BC.SharedCorePrefix D Δ.toBC Γ (v.sharedCore D) (out.sharedCore D) := by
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
  | enterGhost hv hp ih =>
      subst hv
      simpa only [Value.sharedCore] using
        ih hP (hr.append (.ghost rfl rfl (.base rfl rfl)))
  | enterReservedLoan hv hk hp ih =>
      subst hv
      simp only [Value.sharedCore]
      exact .current rfl (ih hP (hr.append (.resLoan rfl rfl (.base rfl rfl))))
  | @cyclicMutLoan π₀ π_b π' v₀ v_c v' vis ℓ Α_c α β τ_p_0 τ_p τ_bc_0 τ_bc τ_f τ_seq P' k' hv hborrow hp ih =>
      subst hv
      have hread := hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hchild := Env.wellFormed_read_at hwf.bindingsWf hread hwf.declsWf
      have hb := hwf.toWellFormed.cml_payload_view hr hborrow List.mem_cons_self
      obtain ⟨hcw, hcl, hcc⟩ := hread.sharedCore_facts hwf hacyc
      simp only [Value.sharedCore]
      refine .shared ?_ hcw hcl hcc (ih hP hread)
      -- TODO(exadt-w3): the shared core of the retained value is now below its image
      -- only by EXTENDED subtyping in a pinned context (`Value.sharedCore_toBC`), while
      -- `BC.SharedCorePrefix.shared` composes PLAIN shared subtyping with the loan's
      -- view `cml_payload_view`.
      exact sorry

/-- Extended counterpart of `BC.SharedSubtype.sourceDepth`, for a pinned view in a
    live shared mode. -/
private theorem extSubtype_pinned_sourceDepth
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {source target : BC.Value} {n : Nat} (hm : ExtModeLive Γ m)
    (hD : D.WellFormed) (hw : source.WellFormed D Δ.toBC)
    (hls : source.AllValidLifetimes Γ) (hlt : target.AllValidLifetimes Γ)
    (hco : BC.AccessCoherent D Δ.toBC Γ source)
    (hs : Pin D Δ (.ext Γ) ∅ m source target)
    (hd : target.sourceDepth = some n) :
    source.sourceDepth = some n := by
  -- TODO(exadt-w3): extended counterpart of `BC.SharedSubtype.sourceDepth` along each step
  -- of the chain (induction on the depth, using the constructor-head inversions of extended
  -- subtyping in a live shared mode; the `-View` rules unfold an ADT into a constructor of
  -- the same depth, as `Shared-Adt-Struct` does); the intermediate types of the chain need
  -- the validity and access coherence assumed at its endpoints.
  sorry

/-- The shared core has the source depth of every all-valid shared view of a
    well-formed, all-valid value. -/
theorem SharedSubtypeVT.sharedCore_sourceDepth
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} (hD : D.WellFormed)
    (hm : ExtModeLive Γ m)
    (v : Value) {τ : BC.Value} {n : Nat} {Α : BC.LftSet} {allow : Bool}
    (hs : SharedSubtypeVT D Δ Γ m v τ) (hw : v.WellFormed D Δ Γ Α allow)
    (hvl : v.AllValidLifetimes Γ) (hco : BC.AccessCoherent D Δ.toBC Γ (v.sharedCore D))
    (htl : τ.AllValidLifetimes Γ) (hd : τ.sourceDepth = some n) :
    (v.sharedCore D).sourceDepth = some n :=
  extSubtype_pinned_sourceDepth hm hD ((hw.weak hD).sharedCore_wf hD)
    (Value.sharedCore_allLive hvl) htl hco (hs.toSharedCore hm.1 hD hw) hd

private theorem EnvRead.sharedCore_sourceDepth
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {pre : Path} {v : Value}
    {τ : BC.Value} {n : Nat} {m : BC.ExtSubtypeMode}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hm : ExtModeLive Γ m)
    (hr : EnvRead Ω pre v) (hs : SharedSubtypeVT D Δ Γ m v τ)
    (htl : τ.AllValidLifetimes Γ) (hd : τ.sourceDepth = some n) :
    (v.sharedCore D).sourceDepth = some n :=
  hs.sharedCore_sourceDepth hwf.declsWf hm v (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
    (hwf.allLive_of_envRead hr) (hr.sharedCore_facts hwf hacyc).2.2 htl hd

/-- Shared views move forward along a zero-projection continuation whose
    endpoints share a view of defined source depth: such a continuation only
    crosses transparent wrappers and cyclic loans, never a conditional or the
    current of a live reservation. -/
theorem PlaceEval.sharedCore_observation_forward
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa} {base target : BC.Value} {n : Nat}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic) (hm : ExtModeLive Γ m)
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = []) (hr : EnvRead Ω pre v)
    (hlb : base.AllValidLifetimes Γ) (hd : base.sourceDepth = some n)
    (hsbase : SharedSubtypeVT D Δ Γ m v base) (htbase : SharedSubtypeVT D Δ Γ m out base)
    (hs : SharedSubtypeVT D Δ Γ m v target) :
    SharedSubtypeVT D Δ Γ m out target := by
  have hD := hwf.declsWf
  have hout := hr.sharedCore_sourceDepth hwf hacyc hm hsbase hlb hd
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
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      exact ih hP (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hm.1 hD rfl hw) htbase (hs.coreChild_skip hm.1 hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterVirtualMutLoan hv hk hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      exact ih hP (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hm.1 hD rfl hw) htbase (hs.coreChild_skip hm.1 hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterFakeMutLoan hv hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      exact ih hP (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hm.1 hD rfl hw) htbase (hs.coreChild_skip hm.1 hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterVirtualBottom hv hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      exact ih hP (hr.append (.bot rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hm.1 hD rfl hw) htbase (hs.coreChild_skip hm.1 hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterActivatedResLoan hv hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      exact ih hP (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hm.1 hD rfl hw) htbase (hs.coreChild_skip hm.1 hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterActivatedResBorrow hv hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      exact ih hP (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hm.1 hD rfl hw) htbase (hs.coreChild_skip hm.1 hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterGhost hv hp ih =>
      subst hv
      exact ih hP (hr.append (.ghost rfl rfl (.base rfl rfl)))
        (hsbase.ghost_inv rfl) htbase (hs.ghost_inv rfl)
        (by simpa only [Value.sharedCore] using hout)
  | enterReservedLoan hv hk hp ih =>
      subst hv
      have hread := hr.append (.resLoan rfl rfl (.base rfl rfl))
      obtain ⟨hcw, hcl, hcc⟩ := hread.sharedCore_facts hwf hacyc
      have hprefix := hp.sharedCorePrefix hwf hacyc hP hread
      simp only [Value.sharedCore, BC.Value.sourceDepth] at hout
      obtain ⟨m₁, hm₁, hmn⟩ := Option.map_eq_some_iff.mp hout
      obtain ⟨m', hm', hle⟩ := hprefix.depth_le hD hcw hcl hcc hm₁
      have hfinal := (EnvRead.sharedCore_sourceDepth hwf hacyc hm
        (hp.envRead_output hread).choose_spec htbase hlb hd)
      rw [hm'] at hfinal
      cases hfinal
      omega
  | @cyclicMutLoan π₀ π_b π' v₀ v_c v' vis ℓ Α_c α β τ_p_0 τ_p τ_bc_0 τ_bc τ_f τ_seq P' k' hv hborrow hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      have hread := hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hchild := Env.wellFormed_read_at hwf.bindingsWf hread hwf.declsWf
      have hb := hwf.toWellFormed.cml_payload_view hr hborrow List.mem_cons_self
      have forward : ∀ {σ : BC.Value},
          SharedSubtypeVT D Δ Γ m (.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq) σ →
          SharedSubtypeVT D Δ Γ m v_c σ := by
        intro σ hσ
        -- TODO(exadt-w3): the view of a cyclic mutable loan is bounded by its shared
        -- core only by EXTENDED subtyping in a pinned context `⟨Γ, X, ∅⟩`
        -- (`SharedSubtypeVT.toSharedCore`); transporting it to the retained value (whose
        -- image is below the loan's future, `cml_payload_view`) by
        -- `SharedSubtypeVT.trans` needs it in `ext(Γ)`.
        exact sorry
      exact ih hP hread (forward hsbase) htbase (forward hs)
        (hread.sharedCore_sourceDepth hwf hacyc hm (forward hsbase) hlb hd)

end BorrowCheck.LLBCA

end

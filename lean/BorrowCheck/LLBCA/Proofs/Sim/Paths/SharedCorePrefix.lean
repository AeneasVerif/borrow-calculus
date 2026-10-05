module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.SourceDepth
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicAccessPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorPullback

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
  | derefShrBorrow hv hl hk hp ih => cases hP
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
  | @cyclicMutLoan π₀ π_b π' v₀ v_c v' vis ℓ Α_c α β τ_p τ_bc τ_f τ_seq P' k' hv hborrow hp ih =>
      subst hv
      have hread := hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hchild := Env.wellFormed_read_at hwf.bindingsWf hread
      have hb := hwf.toWellFormed.cml_payload_view hwf.declsWf hr hborrow List.mem_cons_self
      obtain ⟨hcw, hcl, hcc⟩ := hread.sharedCore_facts hwf hacyc
      simp only [Value.sharedCore]
      exact .shared (.transRule (Value.sharedCore_toBC hwf.declsWf hchild) hb)
        hcw hcl hcc (ih hP hread)

theorem Value.coreChild_allLive {Γ : BC.LftCtx} {v c : Value}
    (hc : v.coreChild = some c) (h : v.AllValidLifetimes Γ) : c.AllValidLifetimes Γ := by
  unfold Value.coreChild at hc
  split at hc
  next => cases hc; exact h.2.2.2
  next => cases hc; exact h.2.2
  next => cases hc; exact h.2.2.1
  next => cases hc; exact h.2
  next => cases hc; exact h.2
  next => cases hc; exact h.2.2.1
  next => cases hc; exact h.2.2.1
  next => cases hc; exact h
  next => cases hc

/-- A view whose head is not a loan has no positive source depth. -/
private theorem SharedSubtype.not_succ_depth
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {κ τ : BC.Value} {n : Nat}
    (hκ : BC.SharedSubtype D Δ Γ κ τ) (hwτ : τ.WellFormed D Δ)
    (htl : τ.AllValidLifetimes Γ) (hd : τ.sourceDepth = some (n + 1))
    (hm : ∀ a c, κ ≠ .mutLoan a c) (hsl : ∀ a c, κ ≠ .shrLoan a c)
    (hrl : ∀ a p c b f, κ ≠ .resLoan a p c b f) : False := by
  obtain ⟨a, p, c, b, f, hp, hc, hlroot⟩ := τ.sourceDepth_succ htl hd
  have hview := BC.SharedSubtype.transRule hκ (hp.toShared hwτ)
  rcases hview.live_reserved_source hlroot.1 with ⟨a', p', c', b', f', he⟩ | ⟨a', c', he⟩ |
      ⟨a', c', he⟩
  · exact hrl _ _ _ _ _ he
  · exact hm _ _ he
  · exact hsl _ _ he

/-- The shared core has the source depth of every all-valid shared view of a
    well-formed, all-valid value. -/
theorem SharedSubtypeVT.sharedCore_sourceDepth
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    (v : Value) {τ : BC.Value} {n : Nat} {Α : BC.LftSet} {allow : Bool}
    (hs : SharedSubtypeVT D Δ Γ v τ) (hw : v.WellFormed D Δ Γ Α allow)
    (hvl : v.AllValidLifetimes Γ) (hco : BC.AccessCoherent D Δ.toBC Γ v.sharedCore)
    (htl : τ.AllValidLifetimes Γ) (hd : τ.sourceDepth = some n) :
    v.sharedCore.sourceDepth = some n := by
  suffices key : ∀ m (v : Value), sizeOf v = m →
      ∀ {τ : BC.Value} {n : Nat} {Α : BC.LftSet} {allow : Bool},
      SharedSubtypeVT D Δ Γ v τ → v.WellFormed D Δ Γ Α allow → v.AllValidLifetimes Γ →
      BC.AccessCoherent D Δ.toBC Γ v.sharedCore → τ.AllValidLifetimes Γ →
      τ.sourceDepth = some n → v.sharedCore.sourceDepth = some n from
    key _ v rfl hs hw hvl hco htl hd
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro v hm τ n Α allow hs hw hvl hco htl hd
  obtain ⟨κ, hcv, hκ⟩ := hs.coreView hD hw (.refl _)
  have hwτ := hs.wellFormed hD hw
  by_cases hleaf : v.CoreLeaf
  · rw [hcv.eq_sharedCore hleaf] at hκ
    exact hκ.sourceDepth hD ((v.sharedCore_shared D Δ Γ hw).wellFormed hD hw)
      (Value.sharedCore_allLive hvl) htl hco hd
  cases hcc : v.coreChild with
  | some c =>
      have hlt := Value.coreChild_size hcc
      rw [hm] at hlt
      obtain ⟨Α', allow', hcw⟩ := Value.coreChild_wellFormed hcc hw
      rw [Value.coreChild_sharedCore hcc] at hco ⊢
      exact ih _ (by omega) c rfl (hs.coreChild_skip hD hcc hw) hcw
        (Value.coreChild_allLive hcc hvl) hco htl hd
  | none =>
      cases v with
      | box c =>
          obtain ⟨κc, rfl, hcvc⟩ := hcv.box_inv
          cases n with
          | zero => simp only [Value.sharedCore, BC.Value.sourceDepth]
          | succ n =>
              exact (SharedSubtype.not_succ_depth hκ hwτ htl hd (by simp) (by simp)
                (by simp)).elim
      | tuple vs =>
          obtain ⟨κs, rfl, hlenκ, hκs⟩ := hcv.tuple_inv
          cases n with
          | zero => simp only [Value.sharedCore, BC.Value.sourceDepth]
          | succ n =>
              exact (SharedSubtype.not_succ_depth hκ hwτ htl hd (by simp) (by simp)
                (by simp)).elim
      | mutBorrow ℓ a₀ α p c =>
          obtain ⟨κc, rfl, hcvc⟩ := hcv.mutBorrow_inv
          cases n with
          | zero => simp only [Value.sharedCore, BC.Value.sourceDepth]
          | succ n =>
              exact (SharedSubtype.not_succ_depth hκ hwτ htl hd (by simp) (by simp)
                (by simp)).elim
      | adt T k cons as args vs =>
          obtain ⟨κs, rfl, hlenκ, hκs⟩ := hcv.adt_inv
          cases n with
          | zero => simp only [Value.sharedCore, BC.Value.sourceDepth]
          | succ n =>
              exact (SharedSubtype.not_succ_depth hκ hwτ htl hd (by simp) (by simp)
                (by simp)).elim
      | ifThenElse s b c other =>
          cases n with
          | zero =>
              exact (hs.conditional_not_constructorHead rfl htl
                ((τ.sourceDepth_zero_iff).mp hd)).elim
          | succ n =>
              have hhead : ∃ κc ρ, κ = .ifThenElse s κc ρ := by
                cases hcv with
                | core he =>
                    subst he
                    cases b with
                    | false =>
                        exact ⟨other, c.sharedCore,
                          by simp only [Value.sharedCore, Bool.false_eq_true, if_false]⟩
                    | true =>
                        exact ⟨c.sharedCore, other, by simp only [Value.sharedCore, if_true]⟩
                | wrapper hc => simp only [Value.coreChild, reduceCtorEq] at hc
                | box hv | mutBorrow hv | resLoan hv | tuple hv | adt hv => cases hv
                | @ifThenElse v' c' κ' κc τ' ρ s' b' hv hcv hc hρ hκ =>
                    cases hv
                    subst hκ
                    cases b with
                    | false => exact ⟨ρ, κc, by simp only [Bool.false_eq_true, if_false]⟩
                    | true => exact ⟨κc, ρ, by simp only [if_true]⟩
              obtain ⟨κc, ρ, rfl⟩ := hhead
              exact (SharedSubtype.not_succ_depth hκ hwτ htl hd (by simp) (by simp)
                (by simp)).elim
      | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
          obtain ⟨κc, rfl, hcvc⟩ := hcv.resLoan_inv
          have hb₀ : BC.LftLive Γ b₀ := hvl.2.2.1
          cases n with
          | zero =>
              exact ((hκ.constructor_resLoan_dead rfl htl
                ((τ.sourceDepth_zero_iff).mp hd)).not_live hb₀).elim
          | succ n =>
              obtain ⟨a, p', c', b, f', hp, hc', hlroot⟩ := τ.sourceDepth_succ htl hd
              have hview := BC.SharedSubtype.transRule hκ (hp.toShared hwτ)
              obtain ⟨hα, hβ, hpc, hcurrent, hf⟩ :=
                hview.live_reserved_current hlroot.1 (fun hdead => hdead.not_live hb₀)
              have hcw := hw.2.2.2.1
              have hsc := (hcvc.shared hcw).trans hD hcw hcurrent
              have hlcore := Value.sharedCore_allLive hvl
              simp only [Value.sharedCore] at hco hlcore ⊢
              have hdepth := ih (sizeOf c) (by subst hm; simp only [Value.resLoan.sizeOf_spec]; omega)
                c rfl hsc hcw hvl.2.2.2.2.1 (hco.resLoan_current hlcore) hlroot.2.2.2.1 hc'
              simp only [BC.Value.sourceDepth, hdepth, Option.map_some]
      | lit q l | var a c | cyclicMutBorrow ℓ Α_c α p c child | shrBorrow ℓ a₀ initial α current
      | deadMutBorrow α p c child | deadShrBorrow α t child | mutLoan vis ℓ a₀ a f ts
      | virtualMutLoan a₀ a child f ts | fakeMutLoan α child | shrLoan vis ℓ α child
      | cyclicMutLoan vis ℓ Α_c α f ts | resBorrow res ℓ a₀ a p ts b₀ β f
      | cyclicResBorrow ℓ Α_c b₀ β f p ts | cyclicResLoan vis ℓ Α_c b₀ β f ts child
      | activatedResLoan α p c β f child | activatedResBorrow α p β f child | bot child t =>
          exact (hleaf (by simp only [Value.CoreLeaf]; exact hcc)).elim

private theorem EnvRead.sharedCore_sourceDepth
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {pre : Path} {v : Value}
    {τ : BC.Value} {n : Nat}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω pre v) (hs : SharedSubtypeVT D Δ Γ v τ)
    (htl : τ.AllValidLifetimes Γ) (hd : τ.sourceDepth = some n) :
    v.sharedCore.sourceDepth = some n :=
  hs.sharedCore_sourceDepth hwf.declsWf v (Env.wellFormed_read_at hwf.bindingsWf hr)
    (hwf.allLive_of_envRead hr) (hr.sharedCore_facts hwf hacyc).2.2 htl hd

/-- Shared views move forward along a zero-projection continuation whose
    endpoints share a view of defined source depth: such a continuation only
    crosses transparent wrappers and cyclic loans, never a conditional or the
    current of a live reservation. -/
theorem PlaceEval.sharedCore_observation_forward
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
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
  | @ifThenElse pre endPath source child out s b other P k hv hp ih =>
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
  | enterDeadMutBorrow hv hk hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr
      exact ih hP (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hD rfl hw) htbase (hs.coreChild_skip hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
  | enterDeadShrBorrow hv hk hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr
      exact ih hP (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
        (hsbase.coreChild_skip hD rfl hw) htbase (hs.coreChild_skip hD rfl hw)
        (by simpa only [Value.sharedCore] using hout)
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
      obtain ⟨m', hm', hle⟩ := hprefix.depth_le hD hcw hcl hcc hm
      have hfinal := (EnvRead.sharedCore_sourceDepth hwf hacyc
        (hp.envRead_output hread).choose_spec htbase hlb hd)
      rw [hm'] at hfinal
      cases hfinal
      omega
  | @cyclicMutLoan π₀ π_b π' v₀ v_c v' vis ℓ Α_c α β τ_p τ_bc τ_f τ_seq P' k' hv hborrow hp ih =>
      subst hv
      have hw := Env.wellFormed_read_at hwf.bindingsWf hr
      have hread := hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hchild := Env.wellFormed_read_at hwf.bindingsWf hread
      have hb := hwf.toWellFormed.cml_payload_view hD hr hborrow List.mem_cons_self
      have forward : ∀ {σ : BC.Value},
          SharedSubtypeVT D Δ Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq) σ →
          SharedSubtypeVT D Δ Γ v_c σ := by
        intro σ hσ
        obtain ⟨κ, hcv, hκ⟩ := hσ.coreView hD hw (.refl _)
        rw [hcv.eq_sharedCore (by simp only [Value.CoreLeaf, Value.coreChild])] at hκ
        simp only [Value.sharedCore] at hκ
        exact (hchild.shared_toBC hD).trans hD hchild (.transRule hb hκ)
      exact ih hP hread (forward hsbase) htbase (forward hs)
        (hread.sharedCore_sourceDepth hwf hacyc (forward hsbase) hlb hd)

end BorrowCheck.LLBCA

end

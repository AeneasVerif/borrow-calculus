module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.AssignFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.FreeFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.LoopFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RefineFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCheckingMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceMatch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceMatchVariants
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceLayout
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSwitch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSymbolicSwitch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.ExpandGraph
public import BorrowCheck.BC.Proofs.ExpandAnnotations
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtr
public import BorrowCheck.LLBCA.Proofs.Sim.Call.OuterAvoids
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceReveal
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceRenaming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedRuntimePrimitives
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableExpand
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CallRealizeA411
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeRefine315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryFresh342
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynExpand372
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynRefine372


@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem operandSymbolicIds_empty (op : BC.Operand) : operandSymbolicIds op = ∅ := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandSymbolicIds op = ∅)
    (motive_2 := fun ops => ∀ acc,
      ops.foldl (fun acc op => acc ∪ operandSymbolicIds op) acc = acc)
  case move => intro p; simp only [operandSymbolicIds]
  case copy => intro p; simp only [operandSymbolicIds]
  case lit => intro lv; simp only [operandSymbolicIds]
  case tuple => intro ops ih; simpa only [operandSymbolicIds] using ih ∅
  case cons => intro T n τs ops ih; simpa only [operandSymbolicIds] using ih ∅
  case nil => intro acc; rfl
  case cons =>
    intro op ops ih ihs acc
    simp only [List.foldl_cons, ih, Finset.union_empty, ihs]

private theorem source_loop_entry
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γf : BC.LftCtx}
    {E : Env} {ν : SymbolicId → SymbolicId} {Ωf : BC.Env}
    (S : Finset SymbolicId) (hi : Env.SimInvariant D Δ Γ [] E)
    (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hle : Γ.Le Γf)
    (hsub : BC.Env.Subtype D Δ.toBC Γ (E.toBCWithSymbolicIds ν) Ωf)
    (hvalid : BC.Env.ValidLifetimes Γf Ωf)
    (hup_r' : ∀ c ∈ E.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ Ωf.bindings → β ∉ τ.lifetimes)
    (hup_f : ∀ c ∈ E.upConstraints, ∀ β, BC.LftLe Γf (some c.longer) (some β) →
      (∀ x τ, (x, τ) ∈ Ωf.bindings → β ∉ τ.lifetimes) ∧
      (∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings → β ∉ v.toBC.lifetimes)) :
    ∃ E' ν', EnvSubtype D Δ Γ E E' ∧ Env.SimInvariant D Δ Γf [] E' ∧
      Function.Injective ν' ∧ NamespaceAgrees S ν ν' ∧ E'.toBCWithSymbolicIds ν' = Ωf ∧
      (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport E.outFrames E'.outFrames ∧ (∀ L Φ, Env.KillCarry D Δ L Φ Γ E Γf E' ∧
        (Env.TrackedUnexposed D L Φ E → Env.TrackedUnexposed D L Φ E')) ∧
      (∀ F, Env.NCarryR_m262B D F E E') ∧
      (∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ E Γf E') ∧
      ∀ F, Env.SynCarry_m372B F E E' := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hsub
  have hs₀ := envSubtype_renameSymbolicIds η.symm hi.core.wellFormedAndLive.declsWf
    (actual_source_wellFormed hi η) hsub
  rw [toBCWithSymbolicIds_perm_pullback] at hs₀
  have hvalid₀ := env_allValid_substSymbolicIds η.symm hvalid
  have hup_r₀ : ∀ c ∈ E.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ (Ωf.substSymbolicIds η.symm).bindings → β ∉ τ.lifetimes := by
    intro c hc β hle' x τ hm
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    rw [BC.Ty.lifetimes_substSymbolicIds]
    exact hup_r' c hc β hle' q.1 q.2 hq
  have hup_f₀ : ∀ c ∈ E.upConstraints, ∀ β, BC.LftLe Γf (some c.longer) (some β) →
      (∀ x τ, (x, τ) ∈ (Ωf.substSymbolicIds η.symm).bindings → β ∉ τ.lifetimes) ∧
      (∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings → β ∉ v.toBC.lifetimes) := by
    intro c hc β hle'
    obtain ⟨h1, h2⟩ := hup_f c hc β hle'
    refine ⟨fun x τ hm => ?_, h2⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    rw [BC.Ty.lifetimes_substSymbolicIds]
    exact h1 q.1 q.2 hq
  obtain ⟨E', hs, hi', hb, hout, hv'⟩ := loop_entry_realization hi hv hle hs₀ hvalid₀ hup_r₀ hup_f₀
  have hX' : ∀ x ∈ E.hidden, x ∉ Γf.live := fun x hx => by
    have h := hi'.hiddenWf.not_live
    simp only [Env.consAnonList_nil] at h
    exact h x (by rwa [EnvSubtype.hidden_eq hs])
  refine ⟨E', η, hs, hi', η.injective, hagree, ?_, hv', ?_,
    fun _ _ => ⟨(Env.KillCarry.of_lftCtxLe hi hle hX').trans
      (Env.KillCarry.of_outFrames_eq hout (fun a ha => by rwa [EnvSubtype.hidden_eq hs] at ha)
        (fun q hq => by rwa [EnvSubtype.anchors_eq hs])
        (Env.hctx_up_of_sub (by rw [hs.2])
          (fun x hx => .inl (by rwa [EnvSubtype.hidden_eq hs]))
          (fun _ _ hl hnh => ⟨hl, fun h => hnh (by rwa [EnvSubtype.hidden_eq hs] at h)⟩))),
      fun hP3 => hP3.of_outFrames_eq hout⟩,
    fun _ => Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
      (fun p => by rw [EnvSubtype.anchors_eq hs]),
    fun _ => (Env.RCarryF_m297A.of_lftCtxLe_m342 hi hle hX').trans
      (Env.RCarryF_m297A.of_hidAnc_m342 hout (fun a => by rw [EnvSubtype.hidden_eq hs])
        (fun p => by rw [EnvSubtype.anchors_eq hs]) hs.2),
    fun _ => Env.SynCarry_m372B.of_outFramesIff_m372B hout
      (fun a => by rw [EnvSubtype.hidden_eq hs]) fun p => by rw [EnvSubtype.anchors_eq hs]⟩
  · exact (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..)
  · rw [hout]
    exact .refl _

/-- A source statement execution without reorganization prefix. -/
private theorem sourceNoPrefix {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_rt : BC.LftCtx} {E : Env}
    {n : Nat} {s s' : BC.Statement} {R : Outcome → Prop}
    (h : ∃ out, EvalStmt D Δ Γ_rt E n s' out ∧ R out) :
    ∃ Γ_rt₀ E₀ out, Reorg D Δ Γ_rt E Γ_rt₀ E₀ ∧ (StmtPrefixFree_m106I s → Γ_rt₀ = Γ_rt ∧ E₀ = E) ∧
      EvalStmt D Δ Γ_rt₀ E₀ n s' out ∧ R out := by
  obtain ⟨out, he, hr⟩ := h
  exact ⟨Γ_rt, E, out, .refl, fun _ => ⟨rfl, rfl⟩, he, hr⟩

private theorem envLayout_subtypeV {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω₁ Ω₂ : BC.Env} (hD : D.WellFormed)
    (hle : BC.Env.LayoutEquivalent D Ω₁ Ω₂)
    (hw₁ : ∀ p ∈ Ω₁.bindings, p.2.WellFormedV D Δ)
    (hw₂ : ∀ p ∈ Ω₂.bindings, p.2.WellFormedV D Δ) :
    BC.Env.Subtype D Δ Γ Ω₁ Ω₂ := by
  rw [BC.Env.Subtype.iff_forall₂]
  unfold BC.Env.LayoutEquivalent at hle
  generalize Ω₁.bindings = ps at *
  generalize Ω₂.bindings = qs at *
  induction hle with
  | nil => exact .nil
  | @cons p q ps qs hp _ ih =>
      exact .cons ⟨hp.1, (hp.2.subtypeV hD Δ Γ ∅ (hw₁ p (List.mem_cons_self ..))
        (hw₂ q (List.mem_cons_self ..))).1⟩
        (ih (fun p hp => hw₁ p (List.mem_cons_of_mem _ hp))
          (fun q hq => hw₂ q (List.mem_cons_of_mem _ hq)))

private theorem bcEnvSubtype_trans_src {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω₁ Ω₂ Ω₃ : BC.Env} (h₁ : BC.Env.Subtype D Δ Γ Ω₁ Ω₂) (h₂ : BC.Env.Subtype D Δ Γ Ω₂ Ω₃) :
    BC.Env.Subtype D Δ Γ Ω₁ Ω₃ := by
  rw [BC.Env.Subtype.iff_forall₂] at h₁ h₂ ⊢
  generalize Ω₁.bindings = bs₁ at *
  generalize Ω₂.bindings = bs₂ at *
  generalize Ω₃.bindings = bs₃ at *
  induction h₁ generalizing bs₃ with
  | nil => cases h₂; exact .nil
  | cons hp _ ih =>
      cases h₂ with
      | cons hq h₂ => exact .cons ⟨hp.1.trans hq.1, BC.Subtype.trans hp.2 hq.2⟩ (ih _ h₂)

private theorem envLayout_validLifetimes {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω₁ Ω₂ : BC.Env}
    (hle : BC.Env.LayoutEquivalent D Ω₁ Ω₂) (hv : BC.Env.ValidLifetimes Γ Ω₁) :
    BC.Env.ValidLifetimes Γ Ω₂ := by
  intro x τ hm
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hm
  obtain ⟨hlen, hrel⟩ := List.forall₂_iff_get.mp hle
  have hk₁ : k < Ω₁.bindings.length := by omega
  have h1 := hrel k hk₁ hk
  have hv₁ := hv Ω₁.bindings[k].1 Ω₁.bindings[k].2 (List.getElem_mem hk₁)
  have h2 : Ω₂.bindings[k].2.ValidLifetimes Γ := (h1.2.allValidLifetimes Γ).mp hv₁
  rwa [hget] at h2

theorem envAccess_validLifetimes {Γ : BC.LftCtx} {Ω : BC.Env} {p : BC.Place} {k : BC.Capa}
    {τ : BC.Ty} {π : BC.Path} (hval : BC.Env.ValidLifetimes Γ Ω)
    (hacc : BC.Env.PlaceProj Γ Ω p k τ π) : τ.ValidLifetimes Γ := by
  cases envAccess_read hacc with
  | base hl hr =>
      obtain ⟨⟨x, τ₀⟩, hget, rfl⟩ := Option.map_eq_some_iff.mp hl
      have hv₀ := hval x τ₀ (List.mem_of_getElem? hget)
      suffices ∀ {t t' : BC.Ty} {Pi : BC.PathElems}, BC.Ty.Read t Pi t' → t.ValidLifetimes Γ →
          t'.ValidLifetimes Γ from this hr hv₀
      intro t t' Pi h
      induction h with
      | empty _ heq => exact fun hv => heq ▸ hv
      | derefBox hv _ _ ih => exact fun h => ih (BC.Ty.ValidLifetimes_box.mp (hv ▸ h))
      | mutBorrow hv _ _ ih => exact fun h => ih (BC.Ty.ValidLifetimes_mutBorrow.mp (hv ▸ h)).2.2
      | shrBorrow hv _ _ ih => exact fun h => ih (BC.Ty.ValidLifetimes_shrBorrow.mp (hv ▸ h)).2
      | mutLoan hv _ _ ih => exact fun h => ih (BC.Ty.ValidLifetimes_mutLoan.mp (hv ▸ h)).2
      | shrLoan hv _ _ ih => exact fun h => ih (BC.Ty.ValidLifetimes_shrLoan.mp (hv ▸ h)).2
      | resLoan hv _ _ ih => exact fun h => ih (BC.Ty.ValidLifetimes_resLoan.mp (hv ▸ h)).2.2.2.1
      | fieldTuple hv hget _ _ ih =>
          exact fun h => ih (BC.Ty.ValidLifetimes_tuple.mp (hv ▸ h) _ (List.mem_of_getElem? hget))
      | fieldCons hv hget _ _ ih =>
          exact fun h => ih (BC.Ty.ValidLifetimes_cons.mp (hv ▸ h) _ (List.mem_of_getElem? hget))

private theorem lftCtx_substLifetimes_eq_self_fn {Γ : BC.LftCtx} (f : Lifetime → Lifetime)
    (hfix : ∀ a ∈ Γ.lifetimes, f a = a) : Γ.substLifetimes f = Γ := by
  have hlive : ∀ a ∈ Γ.live, f a = a := fun a ha => hfix a (BC.LftCtx.live_sub_lifetimes Γ a ha)
  apply BC.LftCtx.ext
  · change Γ.live.image f = Γ.live
    rw [Finset.image_congr hlive, Finset.image_id']
  · change Γ.frozen.image f = Γ.frozen
    rw [Finset.image_congr (fun a ha => hlive a (Γ.frozenLive ha)), Finset.image_id']
  · change Γ.constraints.image (BC.LftConstraint.substLifetimes f) = Γ.constraints
    rw [Finset.image_congr (g := id) (fun c hc => by
      cases c with
      | mk s l =>
          have hcm : (⟨s, l⟩ : BC.LftConstraint) ∈ Γ.constraints := Finset.mem_coe.mp hc
          simp only [BC.LftConstraint.substLifetimes, id]
          rw [hlive s (Γ.liveValid _ hcm).1, hlive l (Γ.liveValid _ hcm).2]),
      Finset.image_id]

private theorem reorg_frozen_eq {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} (h : BC.Reorg D Δ Ξ Ω Ξ' Ω') : Ξ'.frozen = Ξ.frozen := by
  have key : ∀ {a b : BC.LftCtx × BC.Env},
      Relation.ReflTransGen
        (fun a b : BC.LftCtx × BC.Env => BC.DirectReorg D Δ a.1 a.2 b.1 b.2) a b →
      b.1.frozen = a.1.frozen := by
    intro a b hr
    induction hr using Relation.ReflTransGen.trans_induction_on with
    | refl _ => rfl
    | single hs => exact directReorg_frozen_eq hs
    | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  exact key h.toRTG

private theorem frozen_sdiff_liftContext_subset_off {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ_bc Γ_l Γ_rt Γ'_rt Ξ Ξ' : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.RenSubst} {saved : Env}
    (ht : SourceTransport D Δ Γ₀ Γ_bc Γ_l f_d σ saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hfrz : Γ_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ σ.applyLft).frozen)
    (hfrz' : Γ'_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ' σ.applyLft).frozen) :
    Γ_rt.frozen \ (liftContext Γ_bc Ξ σ.applyLft).live ⊆
      Γ'_rt.frozen \ (liftContext Γ_bc Ξ' σ.applyLft).live := by
  have hoff : ∀ β, β ∉ f_d.lifetimes → σ.applyLft β ∉ Γ_l.live := by
    intro β hβ
    let Ξ₀ : BC.LftCtx :=
      { live := f_d.lifetimes.toFinset
        frozen := f_d.lifetimes.toFinset
        constraints := ∅
        frozenLive := fun _ h => h
        liveValid := fun _ h => (Finset.notMem_empty _ h).elim }
    have hfr : BC.Fresh 1 [β] Ξ₀.lifetimes := by
      refine ⟨rfl, List.nodup_singleton β, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      have hxβ : x = β := by simpa using h1
      subst hxβ
      have hx' : x ∈ f_d.lifetimes.toFinset := (BC.LftCtx.mem_lifetimes_iff_live Ξ₀).mp h2
      exact hβ (List.mem_toFinset.mp hx')
    exact (ht.reveal Ξ₀ 1 [β] (fun α hα => List.mem_toFinset.mpr hα) hfr).2 β
      (List.mem_singleton_self β)
  intro a ha
  obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp ha
  rw [hfrz] at ha1
  have hal : a ∈ Γ_l.live :=
    (Finset.mem_union.mp ha1).elim id fun h =>
      absurd ((liftContext Γ_bc Ξ σ.applyLft).frozenLive h) ha2
  refine Finset.mem_sdiff.mpr ⟨hfrz'.symm ▸ Finset.mem_union_left _ hal, fun hm => ?_⟩
  rcases (liftContext_live _ _ _ _).mp hm with hbc | ⟨β, -, rfl⟩
  · exact ha2 ((liftContext_live _ _ _ _).mpr (.inl hbc))
  · by_cases hβ : β ∈ f_d.lifetimes
    · exact ha2 ((liftContext_live _ _ _ _).mpr (.inr ⟨β, Ξ.frozenLive (hsig β hβ), rfl⟩))
    · exact hoff β hβ hal

private theorem evalBlock_prepend_reorg {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ₁ : BC.LftCtx} {E E₁ : Env} {n : Nat} {b : BC.Block} {o : Outcome}
    (hr : Reorg D Δ Γ E Γ₁ E₁) (h : EvalBlock D Δ Γ₁ E₁ n b o) :
    EvalBlock D Δ Γ E n b o := by
  cases h with
  | empty hb hr' ho => exact .empty hb (hr.trans hr') ho
  | seqContinue hb hr' hs ht => exact .seqContinue hb (hr.trans hr') hs ht
  | seqExit hb hr' hs hn => exact .seqExit hb (hr.trans hr') hs hn

private theorem sourceOutcome_of_layoutEquivalent {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {Γ : BC.LftCtx} {σ : BC.RenSubst} {ν ρ : SymbolicId → SymbolicId}
    {F K : Finset SymbolicId} {Out : Set BC.Outcome} {r : BC.Result} {Ξ : BC.LftCtx}
    {Ω₁ Ω₂ : BC.Env} (hD : D.WellFormed)
    (hle : BC.Env.LayoutEquivalent D Ω₁ Ω₂)
    (hw₁ : ∀ p ∈ Ω₁.bindings, p.2.WellFormedV D Δ)
    (hw₂ : ∀ p ∈ Ω₂.bindings, p.2.WellFormedV D Δ)
    (h : SourceOutcomeWithSymbolicIds D Δ f_d Γ σ ν ρ F K Out (.state r Ξ Ω₂)) :
    SourceOutcomeWithSymbolicIds D Δ f_d Γ σ ν ρ F K Out (.state r Ξ Ω₁) := by
  obtain ⟨p, hp, hrel, hgood⟩ := h
  cases p with
  | state r_s Ξ_s Ω_s =>
      obtain ⟨hr, hΞ, hΩ⟩ := hrel
      refine ⟨.state r_s Ξ_s Ω_s, hp, ⟨hr, hΞ, ?_⟩, hgood⟩
      rcases hΩ with hΩ | ⟨hr_u, Ω_m, hsub, hv, hwm, hlay⟩
      · exact .inl (hle.trans hΩ)
      · exact .inr ⟨hr_u, Ω_m, bcEnvSubtype_trans_src (envLayout_subtypeV hD hle hw₁ hw₂) hsub,
          fun hv₁ => hv (envLayout_validLifetimes hle hv₁), hwm, hlay⟩

/-- Construct source statement executions with complete caller evidence.
The CALL interface can recurse only on strictly smaller runtime fuel. -/
private theorem source_statement_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n : Nat}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStepProt D Δ Γ₀)
    (hLower : ∀ m, m < n → SourceStatementLayoutAt D Δ Γ₀ m ∧ SourceBlockLayoutAt D Δ Γ₀ m)
    (s : BC.Statement)
    (hBlocks : ∀ b : BC.Block, BC.Statement.blockRank b < BC.Statement.rank s →
      SourceBlockLayoutFor D Δ Γ₀ n b) : SourceStatementLayoutFor D Δ Γ₀ n s := by
  intro Γ_bc Γ_l Γ_rt Ξ Φ f_d σ saved E ν₀ ν imported protectedSymbols Ω_s Out
    hinj₀ hinj hagree himported hsymbols hprotectedEmpty hprepared hcons_c ht hty hf₀ hf₀_live hcs₀
    hsig hw hcons hfrz hiso hval hinv hb hv hsaved hbc hΦ hP3
  set Ξ_bc : BC.LftCtx := liftContext Γ_bc Ξ σ.applyLft with hΞ_bc_def
  have hL : Γ_l.live ⊆ Γ_rt.frozen := by rw [hfrz]; exact Finset.subset_union_left
  have hρ := prepareCheckingMap_prepared hprepared
  have hfixed := preparedCheckingMap_env hρ
    (Finset.subset_union_left : Ω_s.symbolicIds ⊆ Ω_s.symbolicIds ∪ protectedSymbols.image ν₀)
  have hstate (r : BC.Result) (hm : BC.Outcome.state r Ξ Ω_s ∈ Out) :
      SourceResult D Δ Γ₀ Φ Γ_bc Γ_l f_d σ ν₀ imported protectedSymbols Ω_s.symbolicIds
        Ξ_bc Γ_rt E Out (.state r Γ_rt E) := by
    apply source_state_result (Ω_s := Ω_s) hρ hinj hagree
    · simpa only [hfixed] using hprepared
    · exact hcons
    · exact hfrz
    · exact hiso
    · exact hval
    · exact hinv
    · simpa only [hfixed] using hb
    · exact hv
    · exact hm
    · exact hsig
    · exact hw
  cases s with
  | abort =>
      cases hbc with
      | abort he hOut =>
          subst Out
          exact sourceNoPrefix ⟨.abort, .abort rfl rfl, _, hρ, trivial, trivial⟩
      | assign he | nop he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | nop =>
      cases hbc with
      | nop he hOut =>
          subst Out
          exact sourceNoPrefix ⟨_, .nop rfl rfl, hstate .unit (Set.mem_singleton _)⟩
      | assign he | abort he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | «return» =>
      cases hbc with
      | «return» he hOut =>
          subst Out
          exact sourceNoPrefix ⟨_, .return rfl rfl, hstate .return (Set.mem_singleton _)⟩
      | assign he | abort he | nop he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | «break» m =>
      cases hbc with
      | «break» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact sourceNoPrefix ⟨_, .break rfl rfl, hstate (.break m) (Set.mem_singleton _)⟩
      | assign he | abort he | nop he | «return» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | «continue» m =>
      cases hbc with
      | «continue» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact sourceNoPrefix ⟨_, .continue rfl rfl, hstate (.continue m) (Set.mem_singleton _)⟩
      | assign he | abort he | nop he | «return» he | «break» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | assign p rv =>
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbolicIds ν) (.assign p rv) Out hinj₀ himported rfl
        (fun a ha => (Finset.notMem_empty a (hprotectedEmpty ▸ hsymbols ha)).elim)
        hprotectedEmpty hprepared
        (by simpa only [statementWithSymbolicIds, rvalueWithSymbolicIds_eq_self] using hbc) hsig hw
        (actual_source_wellFormed hinv ν) hb
      simp only [statementWithSymbolicIds, rvalueWithSymbolicIds_eq_self,
        instantiateStatementWithSymbolicIds, instantiateRvalueWithSymbolicIds_eq_subst] at htarget
      have hf : Γ₀.frozen ⊆ Γ_rt.frozen := fun α ha => hL (hf₀ ha)
      have hrvsym : RvalueFnArgsSymbolFree (rv.subst σ) :=
        rvalueFnArgsSymbolFree_subst ht.argsSymbolFree
          (RvalueFnArgsSymbolFree.of_symbolicIds (Finset.subset_empty.mp (hprotectedEmpty ▸ hsymbols)))
      cases htarget with
      | assign hseq hrv_bc hacc_bc hdrop_bc hcompat_bc hwr_bc hOut =>
          injection hseq with hp0 hrv0
          subst hp0
          subst hOut
          rename_i τ_rv Ω_r₁ τ_dest π_dest Ω_r₂
          obtain ⟨η, hη⟩ := exists_namespace_permutation hinj (E.symbolicIds ∪ (imported ∪ protectedSymbols))
          have hinput : E.toBCWithSymbolicIds η = E.toBCWithSymbolicIds ν :=
            E.toBCWithSymbolicIds_congr_of_symbolicIds (fun s hs => hη s (Finset.mem_union_left _ hs))
          have hvalidη : BC.Env.ValidLifetimes Ξ_bc (E.toBCWithSymbolicIds η) := hinput.symm ▸ hval
          have hΩ_av : ∀ z ∈ Γ_rt.live \ Ξ_bc.live, z ∉ (E.toBCWithSymbolicIds η).lifetimes := by
            intro z hz hm
            obtain ⟨⟨x, τ⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
            exact (Finset.mem_sdiff.mp hz).2
              (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalidη x τ hmem) z hzτ)
          rw [← hinput, ← hrv0] at hrv_bc
          obtain ⟨τ_l, hrv_l, hLE_τ, -⟩ := hcons.evalRv_forward hD hrv_bc hΩ_av
          have hvalid₁ : BC.Env.ValidLifetimes Ξ_bc Ω_r₁ := BC.EvalRv.validLifetimes hrv_bc hvalidη
          have hτ_rv_valid : τ_rv.ValidLifetimes Ξ_bc := evalRv_value_allValid hD hrv_bc hvalidη
          have hτ_l_valid : τ_l.ValidLifetimes Ξ_bc := (hLE_τ.allValidLifetimes Ξ_bc).mpr hτ_rv_valid
          obtain ⟨Ω_r₂', hwr_l, hLE_env⟩ := (BC.Env.LayoutEquivalent.refl Ω_r₁).write hLE_τ hwr_bc
          have hvalid₂' : BC.Env.ValidLifetimes Ξ_bc Ω_r₂' := hwr_l.allValid hvalid₁ hτ_l_valid
          have hΩ₁_av : ∀ z ∈ Γ_rt.live \ Ξ_bc.live, z ∉ Ω_r₁.lifetimes := by
            intro z hz hm
            obtain ⟨⟨x, τ⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
            exact (Finset.mem_sdiff.mp hz).2
              (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid₁ x τ hmem) z hzτ)
          obtain ⟨hacc_l, hdest_sub⟩ := hcons.placeProj_env_forward hacc_bc hΩ₁_av (fun _ hc => by cases hc)
          rcases rvalue_sim_framed_of_permutation η hf hcs₀ hty hrv_l hrvsym hinv hv
              (hiso.hup_r' hvalid₁) with
            ⟨Ω₁, v_rv, hrv_ev, hinv₁, hΩ₁_eq, hto_rv, hout₁, hk₁, hX₁, hN₁, hR₁, hSy₁, hv₁,
              hheld₁, hheld2₁⟩ | habort
          · have hdest_wf : τ_dest.WellFormedL D Δ.toBC :=
              assign_target_wellFormed_of_namespace hinv₁ (hΩ₁_eq.symm ▸ hacc_l)
            have hvalue := hinv₁.core.wellFormedAndLive.bindingsWf (.anon, v_rv)
              (by simp [Env.consAnonList, Env.consAnon])
            have hrv_cl : τ_l.Closed := by
              rw [← hto_rv]
              exact BC.Ty.ClosedIn.substSymbolicIds η (hvalue.weak hD).toBC_closed
            have hrv_wfL : τ_l.WellFormedL D Δ.toBC := by
              rw [← hto_rv]
              exact hvalue.toBC.substSymbolicIds (hvalue.weak hD).toBC_closed.toLCv η
            have hrv_bc_wf := evalRv_wellFormed hD hrv_bc (actual_source_wellFormed hinv η)
            have hcompat_l : BC.Compat D τ_l τ_dest :=
              .trans (hLE_τ.compatV hD hrv_wfL hrv_bc_wf.1) hcompat_bc
            have hdest_cl : τ_dest.Closed := (hcompat_l.closed_iff hD).mp hrv_cl
            have hdrop_l : BC.Forgettable D Δ.toBC Γ_rt ∅ false τ_dest :=
              hcons.forgettable_forward hD hdest_wf hdest_cl hdrop_bc
                (fun z hz hm => hΩ₁_av z hz (hdest_sub hm))
                (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
            let P := fun E' : Env => FrameTransport E.outFrames E'.outFrames ∧
              (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ E Ξ E') ∧
              (∀ L Φ, Env.TrackedUncrossableX D L Φ E → Env.TrackedUncrossableX D L Φ E') ∧
              (∀ L Φ, Env.TrackedUnexposed D L Φ E → Env.TrackedUnexposed D L Φ E') ∧
              (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx), Env.RCarryF_m297A D Δ L Ξ E Ξ E') ∧
              Env.SynStep_m372B E E' ∧
              (∀ p ∈ E'.anchors, p ∈ E.anchors) ∧
              ∀ b ∈ E'.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀
            have hA₁ : ∀ q ∈ (Env.consAnon v_rv Ω₁).anchors, q ∈ E.anchors :=
              Env.anchors_sub_of_folds_m262B (by simpa only [Env.consAnonList] using hinv₁.hiddenWf.1)
                (EvalRv.folds_mem hinv.core.wellFormedAndLive.toWellFormed hinv.closedCycles hrv_ev)
                (EvalRv.hidden_mem hinv.core.wellFormedAndLive.toWellFormed hinv.closedCycles hrv_ev)
            have hP₁ : P (Env.consAnon v_rv Ω₁) :=
              ⟨hout₁, hk₁, hX₁, hN₁, hR₁, hSy₁, hA₁, hv₁⟩
            have hfinish : ∀ {Ω_i Ω' p' v old π},
                Env.SimInvariant D Δ Γ_rt [v] Ω_i → P (Env.consAnon v Ω_i) →
                Place Γ_rt Ω_i p' .mut old π → EnvWrite Ω_i π v Ω' → P (Ω'.pushAnon old) := by
              intro Ω_i Ω' p' v old π hi' hP' hp hw'
              obtain ⟨hout, hv'⟩ := assign_write_framed hi' hP'.2.2.2.2.2.2.2 hp hw'
              have hup_eq : (Ω'.pushAnon old).upConstraints = (Env.consAnon v Ω_i).upConstraints := by
                cases hw' with | base _ _ hΩ' => subst hΩ'; simp [Env.pushAnon, Env.consAnon]
              exact ⟨hP'.1.trans (.of_outFrames_eq hout), fun L Φ Ξ => (hP'.2.1 L Φ Ξ).trans
                (Env.KillCarry.of_outFrames_folds hout (fun f =>
                  (EnvWrite.store_folds_perm (place_envRead hp) hw').mem_iff) (by rw [hup_eq])),
                fun L Φ h => (hP'.2.2.1 L Φ h).of_outFrames_eq hout,
                fun L Φ h => (hP'.2.2.2.1 L Φ h).of_outFrames_eq hout,
                fun L Ξ => (hP'.2.2.2.2.1 L Ξ).trans (EvalRv.rCarryF_folds_m342 (Ω := Env.consAnon v Ω_i) hout
                  (fun f => (EnvWrite.store_folds_perm (place_envRead hp) hw').mem_iff) L Ξ hup_eq),
                hP'.2.2.2.2.2.1.trans (Env.SynStep_m372B.of_outFramesAnc_m372B hout
                  (Env.anchors_mem_of_folds fun f hf =>
                    (EnvWrite.store_folds_perm (place_envRead hp) hw').mem_iff.mpr hf)),
                fun q hq => hP'.2.2.2.2.2.2.1 q (Env.anchors_mem_of_folds (fun f hf =>
                  (EnvWrite.store_folds_perm (place_envRead hp) hw').mem_iff.mp hf) q hq), hv'⟩
            rcases assign_sim_realization_step_of_namespace (Q := fun v Ω' => Env.HeldPinned2 Γ_rt [v] Ω')
                (P := P) η.injective
                (Or.inl ⟨Ω₁, v_rv, hrv_ev, hinv₁, hheld₁, hheld2₁, hΩ₁_eq, hto_rv, hP₁⟩)
                (fun hinv₁ hQ hl hr hw => Env.HiddenPinned2W.ofReal
                  (Env.HiddenPinned2.assign hinv₁.hiddenPinned2.real hQ hl hr hw))
                hfinish rfl hD hinv
                (by rwa [rvalueWithSymbolicIds_eq_self]) hacc_l hdrop_l hcompat_l hwr_l
                (hiso.hup_r' hvalid₂') with
              ⟨E', he', hi', hup', hhid', hanc', hbc_eq, hout, hk, -, hNa, hRa, hSa, hAa, hv'⟩ | habort
            · have hiso' : Env.UpIsolated Ξ_bc Γ_rt E' :=
                hiso.of_anchors_hidden hup' hhid' hanc'
              have hval' : BC.Env.ValidLifetimes Ξ_bc (E'.toBCWithSymbolicIds η) :=
                hbc_eq.symm ▸ hvalid₂'
              have hhw_r2' : ∀ q ∈ Ω_r₂'.bindings, q.2.WellFormedV D Δ.toBC :=
                hbc_eq ▸ actual_source_wellFormed hi' η
              have hhw_r2 : ∀ q ∈ Ω_r₂.bindings, q.2.WellFormedV D Δ.toBC :=
                envWrite_wellFormed hD hwr_bc (envAccess_read hacc_bc)
                  hrv_bc_wf.2 hcompat_bc
              have hsrc_out : SourceOutcomeWithSymbolicIds D Δ.toBC f_d Γ_bc σ ν₀ ρ
                  (imported.image ν₀) (protectedSymbols.image ν₀) Out
                  (.state .unit Ξ_bc (E'.toBCWithSymbolicIds η)) := by
                rw [hbc_eq]
                exact sourceOutcome_of_layoutEquivalent hD hLE_env hhw_r2' hhw_r2
                  (hC _ (Set.mem_singleton _))
              have hsim : Outcome.SimFromNs D Δ Γ_l.live Ξ_bc Γ_rt ν₀
                  (imported ∪ protectedSymbols)
                  {o | SourceOutcomeWithSymbolicIds D Δ.toBC f_d Γ_bc σ ν₀ ρ
                    (imported.image ν₀) (protectedSymbols.image ν₀) Out o}
                  (.state .unit Γ_rt E') :=
                ⟨hi', Ξ_bc, η, hcons, BC.LftCtx.ConservativeExt.frozenElimPreserved_refl _ _,
                  hfrz, subset_rfl, hiso', hval', η.injective,
                  fun s hs => (hη s (Finset.mem_union_right _ hs)).trans (hagree s hs), hsrc_out⟩
              have hframe : OutcomeFrame D Δ Γ_l.live Γ₀ Φ Γ_rt E (.state .unit Γ_rt E') :=
                ⟨hout.toOn _, hv', .of_carry (fun _ => hk _ _ _) (fun hP => hNa _ _ hP)
                  (Env.NCarryR_m262B.of_anchorsSub_m262B hL
                    (by simpa only [Env.consAnonList_nil] using hinv.outerUnexposed)
                    (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf) hNa hAa)
                  (.ofF_m342 fun L => hRa L _) (hSa.toCarry _)⟩
              exact sourceNoPrefix ⟨_, he', _, hρ, hsim, hframe⟩
            · exact sourceNoPrefix ⟨.abort, habort, _, hρ, trivial, trivial⟩
          · exact sourceNoPrefix ⟨.abort, .assignAbort rfl habort rfl, _, hρ, trivial, trivial⟩
      | abort he | nop he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he => cases he
  | free p =>
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbolicIds ν) (.free p) Out hinj₀ himported rfl
        (by simp only [statementSymbolicIds, Finset.empty_subset])
        hprotectedEmpty hprepared hbc hsig hw (actual_source_wellFormed hinv ν) hb
      simp only [statementWithSymbolicIds, instantiateStatementWithSymbolicIds] at htarget
      cases htarget with
      | free he hacc hdrop hcompat hwr hOut =>
          injection he with hp
          subst hp
          subst C
          rename_i τ π τ_b Ω_r'
          have hΩ_av : ∀ z ∈ Γ_rt.live \ Ξ_bc.live, z ∉ (E.toBCWithSymbolicIds ν).lifetimes := by
            intro z hz hm
            obtain ⟨⟨x, τ'⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
            exact (Finset.mem_sdiff.mp hz).2
              (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hval x τ' hmem) z hzτ)
          obtain ⟨hacc_l, hbox_sub⟩ := hcons.placeProj_env_forward hacc hΩ_av (fun _ hc => by cases hc)
          have hw_box := BC.Ty.WellFormedV.box_iff.mp
            (envAccess_wellFormed (actual_source_wellFormed hinv ν) hacc_l)
          have hdrop_l : BC.Forgettable D Δ.toBC Γ_rt ∅ false τ :=
            hcons.forgettable_forward hD hw_box.2 hw_box.1 hdrop
              (fun z hz hm => hΩ_av z hz (hbox_sub (by simpa [BC.Ty.lifetimes] using hm)))
              (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
          obtain ⟨E', heval, hinv', himage, hframes, hv'⟩ :=
            free_realization_of_namespace hinj hinv hv hacc_l hdrop_l hcompat hwr
          have hup_free : E'.upConstraints = E.upConstraints := by
            cases heval with
            | free _ _ _ _ _ hw_e hE' ho =>
                injection ho with _ _ hE2
                subst hE2; subst hE'
                cases hw_e with
                | base _ _ hΩw =>
                    subst hΩw
                    rfl
            | assign h | assignAbort h | abort h | nop h | «return» h | «break» h | «continue» h
            | switchBranch h | switchFallback h | switchSymbolic h | «match» h | matchVariants h
            | loopOutOfFuel h | loopContinue h | loopExit h | callOutOfFuel h | callBodyReturn h
            | callBodyStop h | callPtrOutOfFuel h | callPtrBodyReturn h | callPtrBodyStop h =>
                cases h
          have hhid_free : ∀ a ∈ E'.hidden, a ∈ E.hidden := fun a ha => by
            rw [Env.hidden_eq_folds] at ha ⊢
            obtain ⟨f, hf, haf⟩ := List.mem_flatMap.mp ha
            exact List.mem_flatMap.mpr ⟨f, (EvalStmt.free_folds heval f).mp hf, haf⟩
          have hanc_free : ∀ q ∈ E'.anchors, q ∈ E.anchors := fun q hq =>
            (Env.anchors_iff_of_folds_m262B (EvalStmt.free_folds heval) q).mp hq
          have hiso' : Env.UpIsolated Ξ_bc Γ_rt E' :=
            hiso.of_anchors_hidden hup_free hhid_free hanc_free
          have hval' : BC.Env.ValidLifetimes Ξ_bc (E'.toBCWithSymbolicIds ν) := by
            rw [himage]
            exact hwr.allValid hval (by simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes])
          have hmem : BC.Outcome.state .unit Ξ_bc (E'.toBCWithSymbolicIds ν) ∈
              ({BC.Outcome.state .unit Ξ_bc Ω_r'} : Set BC.Outcome) := by
            simp only [Set.mem_singleton_iff, himage]
          have hsim : Outcome.SimFromNs D Δ Γ_l.live Ξ_bc Γ_rt ν₀
              (imported ∪ protectedSymbols) ({BC.Outcome.state .unit Ξ_bc Ω_r'})
              (.state .unit Γ_rt E') :=
            ⟨hinv', Ξ_bc, ν, hcons, BC.LftCtx.ConservativeExt.frozenElimPreserved_refl _ _,
              hfrz, subset_rfl, hiso', hval', hinj, hagree, hmem⟩
          have hframe : OutcomeFrame D Δ Γ_l.live Γ₀ Φ Γ_rt E (.state .unit Γ_rt E') :=
            ⟨by rw [hframes]; exact .refl _, hv',
              .of_outFrames (fun _ => Env.KillCarry.of_outFrames_folds hframes
                (EvalStmt.free_folds heval) (by rw [hup_free])) hframes
                (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hframes)
                  (Env.anchors_iff_of_folds_m262B (EvalStmt.free_folds heval)))
                (.ofF_m342 fun _ => Env.RCarryF_m297A.of_folds_eq_m342 hframes
                  (EvalStmt.free_folds heval) hup_free)
                (Env.SynCarry_m372B.of_outFramesAnc_m372B hframes fun q hq =>
                  (Env.anchors_iff_of_folds_m262B (EvalStmt.free_folds heval) q).mpr hq)⟩
          exact sourceNoPrefix ⟨_, heval, SourceResult.of_sim hρ hsim hC hframe⟩
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | switch p branches fallback =>
      subst protectedSymbols
      have hparts : literalBranchSymbolicIds branches = ∅ ∧ fallbackSymbolicIds fallback = ∅ := by
        exact Finset.union_eq_empty.mp (Finset.subset_empty.mp hsymbols)
      have hfixed : statementWithSymbolicIds ν₀ (.switch p branches fallback) =
          .switch p branches fallback := by
        apply checking_statement_fixed
        intro a ha
        exact (Finset.notMem_empty a (hsymbols ha)).elim
      rw [hfixed] at hbc
      have hΩ_av : ∀ z ∈ Γ_rt.live \ Ξ_bc.live, z ∉ (E.toBCWithSymbolicIds ν).lifetimes := by
        intro z hz hm
        obtain ⟨⟨x, τ'⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
        exact (Finset.mem_sdiff.mp hz).2
          (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hval x τ' hmem) z hzτ)
      cases hbc with
      | switch he hacc hlit hcover hbodies houts hfbody hfout =>
          injection he with hp hbranches hfall
          subst hp; subst hbranches; subst hfall
          rename_i π τ_lit outs out_other
          obtain ⟨ty, rfl⟩ := literal_type_exists hlit
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbolicIds] at hacc_a hlayout
          have hacc_rt := (hcons.placeProj_env_forward hacc_a hΩ_av (fun _ hc => by cases hc)).1
          obtain ⟨q, ⟨transparent, lv⟩, π_v, hplace, htype⟩ :=
            source_literalPlace_layout hinj hinv hacc_rt hlayout
          by_cases hbranch : lv ∈ branches
          · obtain ⟨b, hget⟩ := BC.PartialMap.mem_dom_iff.mp hbranch
            have hbsy : blockSymbolicIds b = ∅ := by
              apply Finset.subset_empty.mp
              simpa only [hparts.1] using literal_branch_symbolicIds hget
            have hbfixed : blockWithSymbolicIds ν₀ b = b := by
              apply checking_block_fixed
              intro a ha
              rw [hbsy] at ha
              exact (Finset.notMem_empty a ha).elim
            have hbeq : branches[lv]'hbranch = b := by
              obtain ⟨_, he⟩ := BC.PartialMap.getElem?_eq_some_iff.1 hget
              exact he
            have hbody := hbodies lv hbranch
            rw [hbeq, ← hbfixed] at hbody
            have hsmall : BC.Statement.blockRank b <
                BC.Statement.rank (BC.Statement.switch p branches fallback) :=
              BC.Statement.blockRank_lt_switch_branch hget
            obtain ⟨out, hebody, hresult⟩ :=
              hBlocks b hsmall (Φ := Φ) hinj₀ hinj hagree himported
                (by simp only [hbsy, Finset.empty_subset]) rfl hprepared hcons_c ht hty hf₀ hf₀_live hcs₀
                hsig hw hcons hfrz hiso hval hinv (.inl hb) hv hsaved hbody hΦ hP3
            refine sourceNoPrefix ⟨out, .switchBranch
              (branches := branches.map (BC.Block.subst σ))
              (fallback := BC.Statement.substFallback σ fallback)
              ?_ hplace ?_ hebody, hresult.mono (houts lv hbranch)⟩
            · simp only [BC.Statement.subst, substLitBranches_eq_map]
            · exact BC.PartialMap.getElem?_map_of_getElem? hget
          · cases hfall : fallback with
            | none => exact (hbranch (hcover hfall lv htype)).elim
            | some b =>
                have hbsy : blockSymbolicIds b = ∅ := by
                  simpa only [hfall, fallbackSymbolicIds] using hparts.2
                have hbfixed : blockWithSymbolicIds ν₀ b = b := by
                  apply checking_block_fixed
                  intro a ha
                  rw [hbsy] at ha
                  exact (Finset.notMem_empty a ha).elim
                have hbody := hfbody b hfall
                rw [← hbfixed] at hbody
                have hsmall : BC.Statement.blockRank b <
                    BC.Statement.rank (BC.Statement.switch p branches fallback) := by
                  rw [hfall]
                  exact BC.Statement.blockRank_lt_switch_fallback p branches b
                obtain ⟨out, hebody, hresult⟩ :=
                  hBlocks b hsmall (Φ := Φ) hinj₀ hinj hagree himported
                    (by simp only [hbsy, Finset.empty_subset]) rfl hprepared hcons_c ht hty hf₀ hf₀_live hcs₀
                    hsig hw hcons hfrz hiso hval hinv (.inl hb) hv hsaved hbody hΦ hP3
                refine sourceNoPrefix ⟨out, .switchFallback
                  (branches := branches.map (BC.Block.subst σ))
                  ?_ hplace ?_ hebody, hresult.mono (hfout b hfall)⟩
                · simp only [BC.Statement.subst, substLitBranches_eq_map,
                    substFallback_eq_map, Option.map_some]
                · exact hbranch
      | switchSymbolic he hdom hget_true hget_false hacc hexp_true htrue hexp_false hfalse hout =>
          injection he with hp hbranches hfall
          subst hp; subst hbranches; subst hfall
          rename_i π s b_true b_false Ω_true Ω_false Out_true Out_false
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbolicIds] at hacc_a hlayout
          have hτ : τ_a = .symbolic s .bool := by
            cases hlayout with
            | refl he => exact he
            | tuple he he' | mutBorrow he he' | shrBorrow he he' | mutLoan he he'
            | shrLoan he he' | resBorrow he he' | resLoan he he' | box he he'
            | adt he he' | cons he he' | bot he he' | ifThenElse he he' | fnPtr he he'
            | variants he he' => cases he'
          subst hτ
          have hacc_rt := (hcons.placeProj_env_forward hacc_a hΩ_av (fun _ hc => by cases hc)).1
          obtain ⟨s_r, vis, transparent, c, π_v, hguard, hrawAccess, hplace⟩ :=
            source_symbolicPlace_tagged hinj hinv hacc_rt
          have hnotImported₀ : s ∉ imported.image ν₀ :=
            source_guard_not_imported hprepared hacc
          have hnotImported : s_r ∉ imported :=
            physical_guard_not_imported hguard hagree hnotImported₀
          have hnotSaved : s_r ∉ saved.symbolicIds := by
            intro hm
            exact hnotImported (himported (Finset.mem_union_left _ hm))
          have hselect : ∃ Ω_c Out_c, BC.Env.Expand s c Ω_s Ω_c ∧
              BC.EvalBlock D f_d.tyVarCtx Ξ Ω_c
                (if c then b_true else b_false) Out_c ∧ Out_c ⊆ Out := by
            cases c with
            | true => exact ⟨_, _, hexp_true, htrue, fun o ho => hout (Or.inl ho)⟩
            | false => exact ⟨_, _, hexp_false, hfalse, fun o ho => hout (Or.inr ho)⟩
          obtain ⟨Ω_c, Out_c, hexp_c, hbody, hsub⟩ := hselect
          have havoid : ∀ a ∈ f_d.tyVarCtx.names,
              s ∉ ((σ.applyTy a).substSymbolicIds ν₀).symbolicIds := by
            intro a ha hm
            rw [BC.Ty.symbolicIds_substSymbolicIds] at hm
            obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hm
            apply hnotImported₀
            refine Finset.mem_image.mpr ⟨t, himported (Finset.mem_union_right _ ?_), hts⟩
            exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ t).mpr
              (Or.inr ⟨a, ha, ht⟩)
          obtain ⟨hi', himage, hagreeE, hvars⟩ :=
            symbolic_switch_branch_state hinj hinv hplace
          rw [hguard] at himage
          have hb₀ : BC.Env.LayoutEquivalent D
              ((E.expandFn s_r c).toBCWithSymbolicIds ν)
              (instantiateEnvWithSymbolicIds ν₀ σ (Ω_s.expandFn s c)) := by
            rw [himage, instantiateEnvWithSymbolicIds_expand c havoid hw]
            exact hb.expandFn s c
          have hw' := hexp_c.wellFormedV hD hw
          have hlayout_c := hexp_c.layoutEquivalent_expandFn hD hw
          have hb' : BC.Env.LayoutEquivalent D
              ((E.expandFn s_r c).toBCWithSymbolicIds ν) (instantiateEnvWithSymbolicIds ν₀ σ Ω_c) :=
            hb₀.trans (source_env_layout_instantiate saved hinj₀ hD (fun x _ => ht.closed x)
              hlayout_c (BC.Env.expand_wellFormed hD s c hw) hw')
          have hval_exp : BC.Env.ValidLifetimes Ξ_bc ((E.expandFn s_r c).toBCWithSymbolicIds ν) := by
            rw [himage]
            intro x τ hm
            obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
            exact BC.Ty.ValidLifetimes.expandFn s c q.2 (hval q.1 q.2 hq)
          have hexp_E : Env.Expand s_r c E (E.expandFn s_r c) :=
            Env.Expand.expandFn _ _ E (fun q hq =>
              (hinv.core.wellFormedAndLive.toWellFormed.bindingsWf q
                (by simpa only [Env.consAnonList_nil] using hq)).weak hD)
          have hiso_exp : Env.UpIsolated Ξ_bc Γ_rt (E.expandFn s_r c) := hiso.expand hexp_E
          have hsubset : Ω_c.symbolicIds ⊆ Ω_s.symbolicIds := by
            rw [← hlayout_c.symbolicIds]
            exact BC.Env.symbolicIds_expand_subset s c _
          have hp' : PreparedSourceNamespace (imported.image ν₀)
              ((∅ : Finset SymbolicId).image ν₀) Ω_c := by
            unfold PreparedSourceNamespace at hprepared ⊢
            exact hprepared.mono_left (Finset.union_subset_union hsubset (Finset.Subset.refl _))
          have hguardsOut : ∀ q ∈ E.outFrames.bindings, q.2.GuardsAgree s_r c :=
            fun q hq => hagreeE.outFrames hq
          have hnotOut := hsaved.toBC_symbols_not_mem hnotSaved
          have hsaved' : FrameTransportOn Γ_l.live saved (E.expandFn s_r c).outFrames := by
            rw [Env.expand_outFrames]
            have hnot : ∀ q ∈ saved.bindings, s_r ∉ q.2.toBC.symbolicIds :=
              fun q hq hm => hnotSaved (Env.symbolicIds_of_mem hq
                (Value.toBC_symbolicIds_subset q.2 hm))
            exact hsaved.expandFn (fun q hq _ => hnot q hq) hguardsOut
          have hf' : FrameTransportOn Γ_l.live E.outFrames (E.expandFn s_r c).outFrames := by
            rw [Env.expand_outFrames]
            exact (FrameTransportOn.refl _).expandFn hnotOut hguardsOut
          have hget_c : branches[BC.Literal.Val.bool c]? = some (if c then b_true else b_false) := by
            cases c with
            | true => exact hget_true
            | false => exact hget_false
          have hbsy : blockSymbolicIds (if c then b_true else b_false) = ∅ := by
            apply Finset.subset_empty.mp
            simpa only [hparts.1] using literal_branch_symbolicIds hget_c
          have hbfixed : blockWithSymbolicIds ν₀ (if c then b_true else b_false) =
              (if c then b_true else b_false) := by
            apply checking_block_fixed
            intro a ha
            rw [hbsy] at ha
            exact (Finset.notMem_empty a ha).elim
          rw [← hbfixed] at hbody
          have hsmall : BC.Statement.blockRank (if c then b_true else b_false) <
              BC.Statement.rank (BC.Statement.switch p branches none) :=
            BC.Statement.blockRank_lt_switch_branch hget_c
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks _ hsmall (Φ := Φ) hinj₀ hinj hagree himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hp' hcons_c ht hty hf₀ hf₀_live hcs₀
              hsig hw' hcons hfrz hiso_exp hval_exp hi' (.inl hb') (hvars Γ₀ hv) hsaved' hbody hΦ
              (Env.TrackedUnexposed.expandFn_m258B s_r c hD hagreeE hP3)
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          have hfinal := SourceResult.recheck himported hroot (hresult.mono hsub)
          have hsubst : BC.Block.subst σ (if c then b_true else b_false) =
              if c then BC.Block.subst σ b_true else BC.Block.subst σ b_false := by
            cases c with
            | true => rfl
            | false => rfl
          rw [hsubst] at hebody
          have hst : EvalStmt D Δ Γ_rt E n
              ((BC.Statement.switch p branches none).subst σ) out := by
            refine .switchSymbolic (branches := branches.map (BC.Block.subst σ))
              (b_true := BC.Block.subst σ b_true) (b_false := BC.Block.subst σ b_false)
              ?_ ?_ ?_ ?_ hrawAccess hplace
              (Env.Expand.expandFn _ _ E (fun q hq =>
                (hinv.core.wellFormedAndLive.toWellFormed.bindingsWf q
                  (by simpa only [Env.consAnonList_nil] using hq)).weak hD))
              hebody
            · simp only [BC.Statement.subst, substLitBranches_eq_map,
                substFallback_eq_map, Option.map_none]
            · rw [BC.PartialMap.map_dom]
              exact hdom
            · exact BC.PartialMap.getElem?_map_of_getElem? hget_true
            · exact BC.PartialMap.getElem?_map_of_getElem? hget_false
          have hwalE : Env.WellFormedAndLive D Δ Γ_rt E := by
            simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
          have hkexp : Env.KillCarry D Δ (fun _ => Γ_l.live) Φ Γ_rt E Γ_rt (E.expandFn s_r c) :=
            Env.KillCarry.expandFn hD hagreeE fun hr => by
              obtain ⟨_, hwv⟩ := hwalE.toWellFormed.wellFormed_read_hctx hr
              exact hwv.weak hD
          exact sourceNoPrefix ⟨out, hst, hfinal.prependOn
            (BC.LftCtx.ConservativeExt.frozenElimPreserved_refl _ _) subset_rfl subset_rfl hf'
            (.of_carry (fun _ => hkexp) (fun hP =>
              Env.TrackedUnexposed.expandFn_m258B s_r c hD hagreeE hP)
              (Env.NCarryR_m262B.of_anchorsEq_m262B
                (fun _ _ h => Env.TrackedUnexposed.expandFn_m258B s_r c hD hagreeE h)
                fun p => by simp only [Env.anchors, Env.folds, Env.expand_bindings,
                  List.flatMap_map, Value.folds_expandFn])
              (.ofF_m342 fun _ => Env.RCarryF_m297A.expandFn_m297A hD hagreeE fun hr => by
                obtain ⟨_, hwv⟩ := hwalE.toWellFormed.wellFormed_read_hctx hr
                exact hwv.weak hD)
              (Env.SynStep_m372B.expandFn_m372B E s_r c |>.toCarry _))⟩
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | matchCons he | matchAdt he | matchVariants he | loop he | call he
      | callPtr he => cases he
  | «match» p branches =>
      subst protectedSymbols
      have hmatch : statementWithSymbolicIds ν₀ (.match p branches) = .match p branches := by
        apply checking_statement_fixed
        intro t ht
        exact (Finset.notMem_empty t (hsymbols ht)).elim
      rw [hmatch] at hbc
      have hΩ_av : ∀ z ∈ Γ_rt.live \ Ξ_bc.live, z ∉ (E.toBCWithSymbolicIds ν).lifetimes := by
        intro z hz hm
        obtain ⟨⟨x, τ'⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
        exact (Finset.mem_sdiff.mp hz).2
          (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hval x τ' hmem) z hzτ)
      cases hbc with
      | matchCons he hacc hn hgetn hbody hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T c τs υs b Out_b
          have hget : branches[c]? = some b := BC.PartialMap.getElem?_eq_some_iff.2 ⟨hn, hgetn⟩
          have hbsy : blockSymbolicIds b = ∅ :=
            Finset.subset_empty.mp ((constructor_branch_symbolicIds hget).trans hsymbols)
          have hbfixed : blockWithSymbolicIds ν₀ b = b := by
            apply checking_block_fixed
            intro t ht
            rw [hbsy] at ht
            exact (Finset.notMem_empty t ht).elim
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbolicIds] at hacc_a hlayout
          have hacc_rt := (hcons.placeProj_env_forward hacc_a hΩ_av (fun _ hc => by cases hc)).1
          have hplace := source_matchPlace_cons hinj hinv hacc_rt hlayout
          rw [← hbfixed] at hbody
          have hsmall : BC.Statement.blockRank b <
              BC.Statement.rank (BC.Statement.match p branches) :=
            BC.Statement.blockRank_lt_match_branch hget
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks b hsmall (Φ := Φ) hinj₀ hinj hagree himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hprepared hcons_c ht hty hf₀ hf₀_live hcs₀
              hsig hw hcons hfrz hiso hval hinv (.inl hb) hv hsaved hbody hΦ hP3
          rcases hplace with ⟨cons, αs, τs', vs, π_v, ζ, φ, hplace⟩ | ⟨τs', vs, V, π_v, hplace⟩
          · refine sourceNoPrefix ⟨out, evalStmt_match_unhidden
              (branches := branches.map (BC.Block.subst σ))
              ?_ hplace ?_ (.refl rfl) hebody (simInvariant_variantsValid hinv),
              hresult.mono hout⟩
            · simp only [BC.Statement.subst, substCtorBranches_eq_map]
            · exact BC.PartialMap.getElem?_map_of_getElem? hget
          · refine sourceNoPrefix ⟨out, .matchVariants
              (branches := branches.map (BC.Block.subst σ))
              ?_ hplace ?_ (.refl rfl) hebody (simInvariant_variantsValid hinv),
              hresult.mono hout⟩
            · simp only [BC.Statement.subst, substCtorBranches_eq_map]
            · exact BC.PartialMap.getElem?_map_of_getElem? hget
      | matchAdt he hacc hdecl hbounds hcover hfresh hΓs hnoshared hσs hwrites hbodies hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T ts T_d αs γs Γs σs Ωs outs
          -- Move any eliminated/hidden lifetimes colliding with ANY branch's revealed `γs k` to fresh names
          classical
          let X_all : Finset Lifetime :=
            (Finset.range T_d.constructors.length).biUnion fun k =>
              if hk : k ∈ branches then ((γs k).map σ.applyLft).toFinset else ∅
          have hγ_X : ∀ x ∈ X_all, x ∉ Ξ_bc.live ∧ x ∉ Γ_rt.frozen := by
            intro x hx
            obtain ⟨k, hk_r, hxk⟩ := Finset.mem_biUnion.mp hx
            have hk_lt : k < T_d.constructors.length := Finset.mem_range.mp hk_r
            have hk_m : k ∈ branches := hcover k hk_lt
            simp only [hk_m, ↓reduceDIte] at hxk
            obtain ⟨hfl_k, hfl_l_k⟩ := ht.reveal Ξ _ (γs k) hsig (hfresh k hk_m)
            have hx_not_bc : x ∉ Ξ_bc.live := fun hl => by
              have hm' : x ∈ ((γs k).map σ.applyLft).toFinset ∩ Ξ_bc.lifetimes :=
                Finset.mem_inter.mpr ⟨hxk, Finset.mem_union_left _ hl⟩
              rw [hfl_k.2.2] at hm'
              exact Finset.notMem_empty x hm'
            refine ⟨hx_not_bc, fun hfr => ?_⟩
            rw [hfrz] at hfr
            rcases Finset.mem_union.mp hfr with h1 | h2
            · obtain ⟨γ₀, hγ₀, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hxk)
              exact hfl_l_k γ₀ hγ₀ h1
            · exact hx_not_bc (Ξ_bc.frozenLive h2)
          have hval_toBC : BC.Env.ValidLifetimes Ξ_bc E.toBC := by
            intro x τ hm
            have hmem_ν : (x, τ.substSymbolicIds ν) ∈ (E.toBCWithSymbolicIds ν).bindings := by
              simp only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds, List.mem_map]
              exact ⟨(x, τ), hm, rfl⟩
            exact (allValidLifetimes_substSymbolicIds ν Ξ_bc τ).mp (hval x _ hmem_ν)
          obtain ⟨Γ'_rt, E_ren, hr_ren, hi_ren, hto_ren, hcons_ren, hfrz_ren, hfep_ren, hiso_ren,
            hv_ren, hf_ren, hγ_not_rt, -, hk_ren, hP3_ren, hN_ren, hR_ren, hS_ren⟩ :=
            reorganization_renameElimAway_framed X_all hγ_X hcons hiso hval_toBC hinv hv
              (fun a ha => hL (hf₀ ha))
          have hto_ren_ν : ∀ μ : SymbolicId → SymbolicId,
              E_ren.toBCWithSymbolicIds μ = E.toBCWithSymbolicIds μ := fun μ => by
            simp only [Env.toBCWithSymbolicIds, hto_ren]
          have hval_ren : BC.Env.ValidLifetimes Ξ_bc (E_ren.toBCWithSymbolicIds ν) := by
            rw [hto_ren_ν]; exact hval
          have hb_ren : BC.Env.LayoutEquivalent D (E_ren.toBCWithSymbolicIds ν)
              (instantiateEnvWithSymbolicIds ν₀ σ Ω_s) := by
            rw [hto_ren_ν]; exact hb
          have hL_ren : Γ_l.live ⊆ Γ'_rt.frozen := by rw [hfrz_ren]; exact hL
          have hcs_ren : ∀ d ∈ Γ₀.constraints, BC.LftLe Γ'_rt (some d.shorter) (some d.longer) := by
            have hk_ren_f := Reorg.keepsFrozen hr_ren
            intro d hd
            exact hk_ren_f.2 d.shorter d.longer
              (hL (hf₀_live (Γ₀.liveValid d hd).1))
              (hL (hf₀_live (Γ₀.liveValid d hd).2)) (hcs₀ d hd)
          have hΩ_ren_av : ∀ z ∈ Γ'_rt.live \ Ξ_bc.live,
              z ∉ (E_ren.toBCWithSymbolicIds ν).lifetimes := by
            intro z hz hm
            obtain ⟨⟨x, τ'⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
            exact (Finset.mem_sdiff.mp hz).2
              (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hval_ren x τ' hmem) z hzτ)
          have hdiff_ren : Γ_rt.frozen \ Ξ_bc.live ⊆ Γ'_rt.frozen \ Ξ_bc.live := by
            rw [hfrz_ren]
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb_ren hacc
          simp only [substCapa, instantiateValueWithSymbolicIds] at hacc_a hlayout
          have hαs : (αs.map BC.LftVar.ofOpt).map (Option.map (BC.LftVar.rename σ.applyLft)) =
              (αs.map (Option.map σ.applyLft)).map BC.LftVar.ofOpt := by
            simp only [List.map_map]
            apply List.map_congr_left
            intro a _
            exact BC.LftVar.map_rename_ofOpt _ a
          rw [hαs] at hlayout
          obtain ⟨ts_a, hlen, rfl, hargs⟩ := hlayout.adt_right
          have hacc_rt := (hcons_ren.placeProj_env_forward hacc_a hΩ_ren_av
            (fun _ hc => by cases hc)).1
          obtain ⟨c, v_m, π_v, hc, hplace, hshape, hbranch⟩ :=
            source_match_folded (imported ∪ ∅) hD hinj hi_ren hv_ren hacc_rt hdecl
          have hcm : c ∈ branches := hcover c hc
          obtain ⟨b, hget⟩ := BC.PartialMap.mem_dom_iff.mp hcm
          have hbeq : branches[c]'hcm = b := by
            obtain ⟨_, he⟩ := BC.PartialMap.getElem?_eq_some_iff.1 hget
            exact he
          have hwritec := hwrites c hcm
          rw [hσs c hcm] at hwritec
          obtain ⟨η, hη⟩ := exists_namespace_permutation hinj₀
            (sourceCallerSymbolicIds f_d σ saved)
          have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
              (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν₀ := by
            apply BC.Ty.substSymbolicIds_congr
            intro s hs
            apply hη
            apply Finset.mem_union_right
            exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
              (Or.inr ⟨a, ha, hs⟩)
          by_cases hexc : T_d.ctorExists c = []
          swap
          · /- A reveal on `E_ren` (after `hr_ren` moved all colliding lifetimes away). -/
            have hcons_nil : Env.consAnonList [] E_ren = E_ren := by simp [Env.consAnonList]
            have hwfE : Env.WellFormedAndLive D Δ Γ'_rt E_ren :=
              hcons_nil ▸ hi_ren.core.wellFormedAndLive
            have haccm := bcEnvAccess_mut_of_noShared hacc (hnoshared c hcm hexc)
            obtain ⟨τ_m, hacc_m, hlayout_m⟩ := source_access_layout ht hinj₀ hsig hw hb_ren haccm
            simp only [substCapa, instantiateValueWithSymbolicIds] at hacc_m hlayout_m
            rw [hαs] at hlayout_m
            obtain ⟨ts_m, hlen_m, rfl, hargs_m⟩ := hlayout_m.adt_right
            have hwa_m := envAccess_wellFormed (actual_source_wellFormed hi_ren ν) hacc_m
            obtain ⟨Ω_r', hwrite_r, hlayout_r, hw'⟩ :=
              source_folded_branch (γs := (γs c).map some) ν₀ σ η himages hD
                (fun x _ => ht.closed x) hdecl hc hw hacc hwa_m hlen_m hargs_m hb_ren hwritec
            have hγsl : ((γs c).map some).map (Option.map σ.applyLft) =
                ((γs c).map σ.applyLft).map some := by
              simp only [List.map_map, Function.comp_def, Option.map_some]
            rw [hγsl] at hwrite_r
            obtain ⟨η', hinput, hagreeη⟩ := runtime_namespace_permutation E_ren hinj (imported ∪ ∅)
            rw [← hinput] at hacc_m hwrite_r
            have hval_ren_η' : BC.Env.ValidLifetimes Ξ_bc (E_ren.toBCWithSymbolicIds η') := by
              rw [hinput]; exact hval_ren
            have hΩ_ren_av' : ∀ z ∈ Γ'_rt.live \ Ξ_bc.live,
                z ∉ (E_ren.toBCWithSymbolicIds η').lifetimes := by
              intro z hz hm
              obtain ⟨⟨x, τ'⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
              exact (Finset.mem_sdiff.mp hz).2
                (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hval_ren_η' x τ' hmem) z hzτ)
            have hacc_m_rt := (hcons_ren.placeProj_env_forward hacc_m hΩ_ren_av'
              (fun _ hc => by cases hc)).1
            obtain ⟨i_r, Pi⟩ := π
            obtain ⟨i_l, c', θ₀, υs, ηs', φ', hc', hpl, hm, hu, hbot, hnd, hlenη⟩ :=
              unfold_transfer η' hi_ren hacc_m_rt hdecl
            obtain ⟨cons, αs', τs', vs, ηs, ζ, φ, rfl, -⟩ | ⟨τs', vs, V, rfl⟩ := hshape
            swap
            · exact (Place.adt_variants_absurd hwfE.toWellFormed (Place.immut_of_mut hpl)
                hplace).elim
            obtain ⟨heqv, -⟩ := Place.adt_agree hwfE.toWellFormed (Place.immut_of_mut hpl) hplace
            injection heqv with _ hcc'
            subst hcc'
            obtain ⟨hfl, hfl_l⟩ := ht.reveal Ξ _ (γs c') hsig (hfresh c' hcm)
            have hγ_sub_X : ∀ x ∈ ((γs c').map σ.applyLft).toFinset, x ∈ X_all := fun x hx =>
              Finset.mem_biUnion.mpr ⟨c', Finset.mem_range.mpr hc', by simp [hcm, hx]⟩
            have hfl_rt : BC.Fresh ηs'.length ((γs c').map σ.applyLft) Γ'_rt.lifetimes := by
              refine ⟨hlenη ▸ hfl.1, hfl.2.1, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
              obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
              exact hγ_not_rt x (hγ_sub_X x hx1) hx2
            obtain ⟨Ω₀, Ω₁, θ₁, τs₁, υs₀, φ₀, hr₀, hfit₀, hpl₀, hm₀, -, hw₁, hinv₁, hsub, hall,
              hvars, hframes, hk₁, hP3r, hNRm, hRRm, hSyR, ⟨ρ_r, hρ_inj, hρ_fix, hup₀, hhid₀, hanc₀⟩⟩ :=
              reveal_sim_framed (Φ := Φ) hD hi_ren hiso_ren.hid_shortcut hacc_m_rt hdecl hc' hpl hm
                hu hbot hnd hfl_rt hwrite_r
            set U_rev := Ω₀.upConstraints.filter fun d => d.shorter ∈ ((γs c').map σ.applyLft).toFinset
            set Γ_u := extendUp Γ'_rt ((γs c').map σ.applyLft) U_rev
            set Ω_u := Ω₁.withUp (Ω₀.upConstraints \ U_rev)
            have hγΓ : ∀ γ ∈ (γs c').map σ.applyLft, γ ∉ Γ'_rt.lifetimes := fun γ hγ =>
              hγ_not_rt γ (hγ_sub_X γ (List.mem_toFinset.mpr hγ))
            have hγ_live_rt : ∀ γ ∈ (γs c').map σ.applyLft, γ ∉ Γ'_rt.live := fun γ hγ hl =>
              hγΓ γ hγ (BC.LftCtx.live_sub_lifetimes _ γ hl)
            have hγne : (γs c').map σ.applyLft ≠ [] := by
              intro h
              apply hexc
              apply List.eq_nil_of_length_eq_zero
              rw [← hfl.1, h, List.length_nil]
            have hΓc : liftContext Γ_bc (Γs c') σ.applyLft =
                Ξ_bc.extend ((γs c').map σ.applyLft) [] := by
              rw [hΓs c' hcm]
              exact liftContext_extend_nil Γ_bc Ξ σ.applyLft (γs c')
            have hsig' : ∀ α ∈ f_d.lifetimes, α ∈ (Γs c').frozen := by
              rw [hΓs c' hcm, BC.LftCtx.extend_nil_frozen]
              exact hsig
            have hΩ₀_iso : Env.UpIsolated Ξ_bc Γ'_rt Ω₀ := by
              have hΓ_eq : Γ'_rt.substLifetimes ρ_r = Γ'_rt :=
                lftCtx_substLifetimes_eq_self_fn ρ_r hρ_fix
              have hbc_eq : Ξ_bc.substLifetimes ρ_r = Ξ_bc :=
                lftCtx_substLifetimes_eq_self_fn ρ_r fun a ha =>
                  hρ_fix a (BC.LftCtx.live_sub_lifetimes _ a
                    (hcons_ren.live_sub ((BC.LftCtx.mem_lifetimes_iff_live _).mp ha)))
              have h := hiso_ren.substLifetimes_inj hρ_inj
              rw [hΓ_eq, hbc_eq] at h
              exact h.of_anchors_hidden hup₀ hhid₀ hanc₀
            have hU_sh : ∀ d ∈ U_rev, d.shorter ∈ ((γs c').map σ.applyLft) := fun d hd =>
              List.mem_toFinset.mp (Finset.mem_filter.mp hd).2
            have hU_lg : ∀ d ∈ U_rev, d.longer ∈ Γ'_rt.live ∧
                ∀ y ∈ Ξ_bc.live, ¬ BC.LftLe Γ'_rt (some d.longer) (some y) := fun d hd =>
              ⟨hΩ₀_iso.target_live d (Finset.mem_filter.mp hd).1,
               hΩ₀_iso.target_isolated d (Finset.mem_filter.mp hd).1⟩
            have hext := hcons_ren.extend_up hγ_live_rt hU_sh hU_lg
            have hcons_u : BC.LftCtx.ConservativeExt (Ξ_bc.extend ((γs c').map σ.applyLft) []) Γ_u :=
              hext.2.2.1
            have hΓ_u_frz_eq : Γ_u.frozen = Γ'_rt.frozen := hext.2.1
            have hfrz_u : Γ_u.frozen = Γ_l.live ∪ (Ξ_bc.extend ((γs c').map σ.applyLft) []).frozen := by
              rw [hΓ_u_frz_eq, BC.LftCtx.extend_nil_frozen, hfrz_ren, hfrz]
            have hfep_u : BC.LftCtx.FrozenElimPreserved Ξ_bc Γ'_rt
                (Ξ_bc.extend ((γs c').map σ.applyLft) []) Γ_u :=
              BC.LftCtx.ConservativeExt.frozenElimPreserved_extend_up hγ_live_rt hU_sh hU_lg
            have hhr₀ := place_envRead hpl₀
            have hh_sub : ∀ x ∈ Ω₁.hidden, x ∈ Ω₀.hidden := fun x hx => by
              have hp := hw₁.hidden_perm hhr₀
              have hmem : x ∈ Ω₁.hidden ++
                  (Value.adt T c' false (some (αs.map (Option.map σ.applyLft), θ₁))
                    τs₁ υs₀ ((γs c').map σ.applyLft) none φ₀).hidden :=
                List.mem_append_left _ hx
              rw [hp.mem_iff, List.mem_append] at hmem
              rcases hmem with h1 | h2
              · exact h1
              · exact hhr₀.hidden_subset x (by simp only [Value.hidden] at h2 ⊢; exact List.mem_append_right _ h2)
            have hγ_nh : ∀ γ ∈ (γs c').map σ.applyLft, γ ∉ Ω₁.hidden := fun γ hγ hmem => by
              have hlive_u : γ ∈ Γ_u.live := by
                change γ ∈ (Γ'_rt.extend ((γs c').map σ.applyLft) _).live
                rw [hext.1]
                exact Finset.mem_union_right _ (List.mem_toFinset.mpr hγ)
              have hhw_u : Env.HiddenWf Γ_u Ω_u := by
                simpa only [Env.consAnonList_nil] using hinv₁.hiddenWf
              exact hhw_u.not_live γ hmem hlive_u
            have ha_sub : ∀ q ∈ Ω₁.anchors, q ∈ Ω₀.anchors := fun q hq =>
              (hw₁.anchors_mem_iff hhr₀ (by simp [Value.anchorList, Value.folds, foldAnchors]) q).mp hq
            have hiso_u : Env.UpIsolated (Ξ_bc.extend ((γs c').map σ.applyLft) []) Γ_u Ω_u :=
              hΩ₀_iso.unfold hcons_ren hγ_live_rt hh_sub hγ_nh ha_sub
            have hall_bc : BC.Env.ValidLifetimes (Ξ_bc.extend ((γs c').map σ.applyLft) []) Ω_r' := by
              have hΓγ : ∀ a, BC.LftLive Ξ_bc a →
                  BC.LftLive (Ξ_bc.extend ((γs c').map σ.applyLft) []) a :=
                fun a ha => (BC.LftCtx.extend_nil_live _ _ a).mpr (.inl ha)
              have hroot : BC.Env.ValidLifetimes (Ξ_bc.extend ((γs c').map σ.applyLft) [])
                  (E_ren.toBCWithSymbolicIds η') := fun x τ hm =>
                BC.Ty.ValidLifetimes.monoLive hΓγ (hval_ren_η' x τ hm)
              have hva := BC.Ty.ValidLifetimes_adt.mp
                (envAccess_validLifetimes hval_ren_η' hacc_m)
              have hnew : (BC.Ty.cons T c' ts_m (T_d.fieldTypesExists c'
                  (αs.map (Option.map σ.applyLft)) ts_m
                  (((γs c').map σ.applyLft).map some))).ValidLifetimes
                  (Ξ_bc.extend ((γs c').map σ.applyLft) []) :=
                BC.Ty.ValidLifetimes_cons.mpr fun υ hυ =>
                  BC.TypeDecl.fieldTypesExists_allLive
                    (fun α hα => by
                      have h := BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))
                      cases α with
                      | none => exact Or.inl rfl
                      | some a => exact BC.LftValid_some.mpr (hΓγ a (BC.LftValid_some.mp h)))
                    (fun τ hτ => BC.Ty.ValidLifetimes.monoLive hΓγ (hva.2 τ hτ)) c'
                    (fun γ hγ => by
                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hγ
                      exact BC.LftValid_some.mpr ((BC.LftCtx.extend_nil_live _ _ a).mpr (.inr ha))) hυ
              exact bcEnvWrite_allValid hwrite_r hroot hnew
            have hΓ₀_rt : ∀ a ∈ Γ₀.frozen, a ∈ Γ'_rt.lifetimes :=
              fun a ha => BC.LftCtx.live_sub_lifetimes _ a
                (Γ'_rt.frozenLive (hfrz_ren.symm ▸ hL (hf₀ ha)))
            -- Follow `Ω_u` by `runtime_subtype_framed_rt` so the branch enters directly at `Ω_r'`
            obtain ⟨Γ_u', Ω_u', ν_u', hr_sub, hi_u', hcons_u', hfrz_u', hfep_u', hiso_u', hval_u',
              hn_u', ha_u', hb_u', hv_u', hf_u', hk_u', hN_u', hR_u', hSy_u'⟩ :=
              runtime_subtype_framed_rt (Φ := Φ) (imported ∪ ∅) hinv₁ η'.injective hcons_u hiso_u
                (hvars Γ₀ hΓ₀_rt hv_ren) hsub hall_bc
            have hagree' : NamespaceAgrees (imported ∪ ∅) ν₀ ν_u' :=
              fun s hs => (ha_u' s hs).trans ((hagreeη s hs).trans (hagree s hs))
            have hsubset : (Ωs c' hcm).symbolicIds ⊆ Ω_s.symbolicIds :=
              envWrite_symbolicIds_subset hwritec
                ((source_unfold_symbolicIds_subset hD hdecl hc).trans
                  (envRead_symbolicIds_subset (envAccess_read hacc)))
            have hp' : PreparedSourceNamespace (imported.image ν₀)
                ((∅ : Finset SymbolicId).image ν₀) (Ωs c' hcm) := by
              unfold PreparedSourceNamespace at hprepared ⊢
              exact hprepared.mono_left
                (Finset.union_subset_union hsubset (Finset.Subset.refl _))
            have hbsy : blockSymbolicIds b = ∅ :=
              Finset.subset_empty.mp ((constructor_branch_symbolicIds hget).trans hsymbols)
            have hbfixed : blockWithSymbolicIds ν₀ b = b := by
              apply checking_block_fixed
              intro s hs
              rw [hbsy] at hs
              exact (Finset.notMem_empty s hs).elim
            have hsmall : BC.Statement.blockRank b <
                BC.Statement.rank (BC.Statement.match p branches) :=
              BC.Statement.blockRank_lt_match_branch hget
            have hbody := hbodies c' hcm
            rw [hbeq, ← hbfixed] at hbody
            have hL_u : Γ_l.live ⊆ Γ_u.frozen := by rw [hΓ_u_frz_eq]; exact hL_ren
            have hcs_u' : ∀ d ∈ Γ₀.constraints, BC.LftLe Γ_u' (some d.shorter) (some d.longer) := by
              have hU_lv : ∀ d ∈ U_rev, d.shorter ∈ ((γs c').map σ.applyLft).toFinset ∧
                  d.longer ∈ Γ'_rt.live := fun d hd =>
                ⟨(Finset.mem_filter.mp hd).2, (hU_lg d hd).1⟩
              have hsub_u : Γ'_rt.constraints ⊆ Γ_u.constraints := fun d hd =>
                (mem_extendUp_constraints hU_lv).mpr (.inl hd)
              have h1 : ∀ d ∈ Γ₀.constraints, BC.LftLe Γ_u (some d.shorter) (some d.longer) :=
                fun d hd => BC.LftLe.of_constraints_live hsub_u (hcs_ren d hd)
                  d.shorter rfl (Γ'_rt.frozenLive (hL_ren (hf₀_live (Γ₀.liveValid d hd).1)))
              have hk_sub := Reorg.keepsFrozen hr_sub
              intro d hd
              exact hk_sub.2 d.shorter d.longer
                (hL_u (hf₀_live (Γ₀.liveValid d hd).1))
                (hL_u (hf₀_live (Γ₀.liveValid d hd).2))
                (h1 d hd)
            have hP3_u' : Env.TrackedUnexposed D (fun _ => Γ_l.live) Φ Ω_u' :=
              (hk_u' (fun _ => Γ_l.live) (fun _ => hL_u) hΦ
                (hP3r _ _ (fun _ => hL_ren) (hP3_ren _ _ (fun _ => hL) hP3))).2
            obtain ⟨out, hebody, hresult⟩ :=
              hBlocks b hsmall (Φ := Φ) hinj₀ hn_u' hagree' himported
                (by simp only [hbsy, Finset.empty_subset]) rfl hp' hcons_c ht hty hf₀ hf₀_live hcs_u'
                hsig' hw' (hΓc.symm ▸ hcons_u') (hΓc.symm ▸ (hfrz_u'.trans hfrz_u))
                (hΓc.symm ▸ hiso_u') (hΓc.symm ▸ (hb_u'.symm ▸ hval_u')) hi_u'
                (.inl (hb_u'.symm ▸ hlayout_r))
                hv_u' (((hsaved.trans (hf_ren.mono hL)).trans (hframes.mono hL_ren)).trans
                  (hf_u'.mono hL_u)) hbody hΦ hP3_u'
            replace hebody := evalBlock_prepend_reorg hr_sub hebody
            obtain ⟨root, hl₀, -⟩ : ∃ root, Ω₀.lookup i_l = some root ∧
                Read root (BC.PathElems.toLLBCA Pi)
                  (.adt T c' false (some (αs.map (Option.map σ.applyLft), θ₁)) τs₁ υs₀
                    ((γs c').map σ.applyLft) none φ₀) := by
              cases place_envRead hpl₀ with
              | base hl hrd => exact ⟨_, hl, hrd⟩
            have hw₁' : EnvWrite (Ω₀.rename (renameMap ((γs c').map σ.applyLft)
                ((γs c').map σ.applyLft))) ⟨i_l, BC.PathElems.toLLBCA Pi⟩
                (.adt T c' true none τs₁ (υs₀.map (Value.rename (renameMap
                  ((γs c').map σ.applyLft) ((γs c').map σ.applyLft)))) [] none false) Ω₁ := by
              rw [Env.rename_renameMap_self, Values.rename_renameMap_self]
              exact hw₁
            have hroot := prepareCheckingMap_prepared hprepared
            simp only [Finset.image_empty, Finset.union_empty] at hroot
            have hfinal := SourceResult.recheck himported hroot
              (hresult.mono (hout c' hcm))
            have hst : EvalStmt D Δ Γ'_rt Ω₀ n
                ((BC.Statement.match p branches).subst σ) out := by
              simp only [BC.Statement.subst, substCtorBranches_eq_map]
              exact .match (U := U_rev) rfl (Place.immut_of_mut hpl₀)
                (BC.PartialMap.getElem?_map_of_getElem? hget)
                (fun _ => ⟨hm₀.noShared hl₀, .emptyDead rfl⟩) (fresh_self hfl_rt.2.1 hγΓ)
                rfl (by rw [Env.rename_renameMap_self]) rfl (fun h => absurd h hγne)
                (fun _ => ⟨Ω₁, hw₁', by rw [Env.rename_renameMap_self]⟩) (.refl rfl) hebody
                (simInvariant_variantsValid hinv₁)
            rw [hΓc] at hfinal
            have hdiff_u : Γ'_rt.frozen \ Ξ_bc.live ⊆
                Γ_u.frozen \ (Ξ_bc.extend ((γs c').map σ.applyLft) []).live := by
              intro a ha
              obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ha
              refine Finset.mem_sdiff.mpr ⟨hext.2.1.symm ▸ h1, fun hm => ?_⟩
              rcases (BC.LftCtx.extend_nil_live _ _ a).mp hm with hbc | hγm
              · exact h2 hbc
              · exact hγΓ a hγm (BC.LftCtx.live_sub_lifetimes _ a (Γ'_rt.frozenLive h1))
            have hdiff_u' : Γ_u.frozen \ (Ξ_bc.extend ((γs c').map σ.applyLft) []).live ⊆
                Γ_u'.frozen \ (Ξ_bc.extend ((γs c').map σ.applyLft) []).live := by
              rw [hfrz_u']
            exact ⟨Γ'_rt, Ω₀, out, hr_ren.trans hr₀, fun h => (h.1 p branches rfl).elim, hst,
              ((hfinal.prependOn hfep_u' subset_rfl hdiff_u' (hf_u'.mono hL_u)
                (.of_prepared hk_u' hN_u' hR_u' hSy_u' hL_u)).prependOn hfep_u
                (by rw [BC.LftCtx.extend_nil_frozen]) hdiff_u (hframes.mono hL_ren)
                ⟨fun _ hP3' => ⟨hk₁ _ (fun _ => hL_ren) hP3', hP3r _ _ (fun _ => hL_ren) hP3'⟩,
                  hNRm.mono hL_ren, hRRm.mono_m342 hL_ren, hSyR.mono hL_ren⟩).prependOn
                hfep_ren subset_rfl hdiff_ren (hf_ren.mono hL)
                ⟨fun _ hP3' => ⟨hk_ren _ _ (fun _ => hL), hP3_ren _ _ (fun _ => hL) hP3'⟩,
                  hN_ren.mono hL, hR_ren.mono_m342 hL, hS_ren.mono hL⟩⟩
          have hγ : γs c = [] := List.eq_nil_of_length_eq_zero (by
            have h := (hfresh c hcm).1
            rwa [hexc, List.length_nil] at h)
          have hΓc : Γs c = _ := hΓs c hcm
          rw [hγ, BC.LftCtx.extend_nil_nil] at hΓc
          have hwrite := hwritec
          rw [hγ, List.map_nil] at hwrite
          obtain ⟨Ω_a', hwrite_a, hlayout_a, hw'⟩ :=
            source_folded_branch ν₀ σ η himages hD (fun x _ => ht.closed x) hdecl hc hw hacc
              (envAccess_wellFormed (actual_source_wellFormed hi_ren ν) hacc_a)
              hlen hargs hb_ren hwrite
          simp only [List.map_nil, show ∀ n αs τs, T_d.fieldTypesExists n αs τs [] =
              T_d.fieldTypes n αs τs from fun n αs τs =>
            BC.TypeDecl.fieldTypesExists_replicate_none T_d n αs τs 0] at hwrite_a
          obtain ⟨E', ν', href, hi', hn', ha', hb', hv', hf', hk', hRk'⟩ := hbranch Ω_a' hexc hwrite_a
          have hiso' : Env.UpIsolated Ξ_bc Γ'_rt E' :=
            hiso_ren.of_anchors_hidden (Refine.upConstraints_eq href)
              (fun _ h => (Refine.hidden_eq href).symm ▸ h)
              (fun p hp => (Refine.anchors_iff href hD p).mp hp)
          have hval' : BC.Env.ValidLifetimes Ξ_bc (E'.toBCWithSymbolicIds ν') := by
            have hva := BC.Ty.ValidLifetimes_adt.mp
              (envAccess_validLifetimes hval_ren hacc_a)
            have hnew : (BC.Ty.cons T c ts_a (T_d.fieldTypes c (αs.map (Option.map σ.applyLft)) ts_a)).ValidLifetimes
                Ξ_bc :=
              BC.Ty.ValidLifetimes_cons.mpr fun υ hυ =>
                BC.TypeDecl.fieldTypes_allLive
                  (fun α hα => BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα)))
                  hva.2 c hυ
            exact envLayout_validLifetimes hb'.symm (bcEnvWrite_allValid hwrite_a hval_ren hnew)
          have hagree' : NamespaceAgrees (imported ∪ ∅) ν₀ ν' :=
            fun s hs => (ha' s hs).trans (hagree s hs)
          have hsubset : (Ωs c hcm).symbolicIds ⊆ Ω_s.symbolicIds :=
            envWrite_symbolicIds_subset hwrite
              ((source_unfold_symbolicIds_subset hD hdecl hc).trans
                (envRead_symbolicIds_subset (envAccess_read hacc)))
          have hp' : PreparedSourceNamespace (imported.image ν₀)
              ((∅ : Finset SymbolicId).image ν₀) (Ωs c hcm) := by
            unfold PreparedSourceNamespace at hprepared ⊢
            exact hprepared.mono_left (Finset.union_subset_union hsubset (Finset.Subset.refl _))
          have hbsy : blockSymbolicIds b = ∅ :=
            Finset.subset_empty.mp ((constructor_branch_symbolicIds hget).trans hsymbols)
          have hbfixed : blockWithSymbolicIds ν₀ b = b := by
            apply checking_block_fixed
            intro s hs
            rw [hbsy] at hs
            exact (Finset.notMem_empty s hs).elim
          have hsmall : BC.Statement.blockRank b <
              BC.Statement.rank (BC.Statement.match p branches) :=
            BC.Statement.blockRank_lt_match_branch hget
          have hbody := hbodies c hcm
          rw [hΓc, hbeq] at hbody
          rw [← hbfixed] at hbody
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks b hsmall (Φ := Φ) hinj₀ hn' hagree' himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hp' hcons_c ht hty hf₀ hf₀_live hcs_ren
              hsig hw' hcons_ren (hfrz_ren.trans hfrz) hiso' hval' hi'
              (.inl (hb'.trans hlayout_a)) hv' ((hsaved.trans (hf_ren.mono hL)).trans (hf'.toOn _))
              hbody hΦ (Env.TrackedUnexposed.refine_m258B href (hP3_ren _ _ (fun _ => hL) hP3))
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          have hfinal := SourceResult.recheck himported hroot
            (hresult.mono (hout c hcm))
          have hst : EvalStmt D Δ Γ'_rt E_ren n
              ((BC.Statement.match p branches).subst σ) out := by
            rcases hshape with ⟨cons, αs', τs', vs, ηs, ζ, φ, rfl, hηs⟩ | ⟨τs', vs, V, rfl⟩
            · obtain rfl := hηs hexc
              refine evalStmt_match_unhidden (branches := branches.map (BC.Block.subst σ))
                ?_ hplace ?_ (href.toRaw hD hi_ren) hebody (simInvariant_variantsValid hi')
              · simp only [BC.Statement.subst, substCtorBranches_eq_map]
              · exact BC.PartialMap.getElem?_map_of_getElem? hget
            · refine .matchVariants (branches := branches.map (BC.Block.subst σ))
                ?_ hplace ?_ (href.toRaw hD hi_ren) hebody (simInvariant_variantsValid hi')
              · simp only [BC.Statement.subst, substCtorBranches_eq_map]
              · exact BC.PartialMap.getElem?_map_of_getElem? hget
          exact ⟨Γ'_rt, E_ren, out, hr_ren, fun h => (h.1 p branches rfl).elim, hst,
            (hfinal.prepend (BC.LftCtx.ConservativeExt.frozenElimPreserved_refl _ _)
              subset_rfl subset_rfl hf' (.of_carry (fun _ => hk' _ _ fun _ => hL_ren) (fun hP =>
              Env.TrackedUnexposed.refine_m258B href hP)
              (Env.NCarryR_m262B.of_anchorsEq_m262B
                (fun _ _ h => Env.TrackedUnexposed.refine_m258B href h)
                (Refine.anchors_iff href hD)) (.ofF_m342 hRk')
              ((Refine.synStep_m372B href hD).toCarry _))).prependOn
              hfep_ren subset_rfl hdiff_ren (hf_ren.mono hL)
              ⟨fun _ hP3' => ⟨hk_ren _ _ (fun _ => hL), hP3_ren _ _ (fun _ => hL) hP3'⟩,
                hN_ren.mono hL, hR_ren.mono_m342 hL, hS_ren.mono hL⟩⟩
      | matchVariants he hacc hdecl hbounds hcover hwrites hbodies hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T ts T_d V Ωs outs
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa] at hacc_a
          rw [instantiateValueWithSymbolicIds_variants] at hlayout
          obtain ⟨us, W, rfl, hlenτ, hτ, -, hnoneW, hlensW, hfieldsW⟩ := hlayout.variants_right
          have hacc_rt := (hcons.placeProj_env_forward hacc_a hΩ_av (fun _ hc => by cases hc)).1
          obtain ⟨c, υs_a, v_m, π_v, hυa, hplace, hshape, hbranch⟩ :=
            source_match_variants (imported ∪ ∅) hD hinj hinv hv hacc_rt hdecl
          obtain ⟨υs, hυ⟩ : ∃ υs, BC.Variants.lookup V c = some υs := by
            cases h' : BC.Variants.lookup V c with
            | none =>
                have hn : BC.Variants.lookup (V.map (Option.map (List.map
                    (instantiateValueWithSymbolicIds ν₀ σ)))) c = none := by
                  rw [BC.Variants.lookup_map_optMap, h']
                  rfl
                rw [(hnoneW c).mpr hn] at hυa
                cases hυa
            | some υs => exact ⟨υs, rfl⟩
          have hυi : BC.Variants.lookup (V.map (Option.map (List.map
              (instantiateValueWithSymbolicIds ν₀ σ)))) c =
              some (υs.map (instantiateValueWithSymbolicIds ν₀ σ)) := by
            rw [BC.Variants.lookup_map_optMap, hυ]
            rfl
          have hcm : c ∈ branches := hcover c υs hυ
          obtain ⟨b, hget⟩ := BC.PartialMap.mem_dom_iff.mp hcm
          have hbeq : branches[c]'hcm = b := by
            obtain ⟨_, he⟩ := BC.PartialMap.getElem?_eq_some_iff.1 hget
            exact he
          obtain ⟨η, hη⟩ := exists_namespace_permutation hinj₀
            (sourceCallerSymbolicIds f_d σ saved)
          have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
              (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν₀ := by
            apply BC.Ty.substSymbolicIds_congr
            intro s hs
            apply hη
            apply Finset.mem_union_right
            exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
              (Or.inr ⟨a, ha, hs⟩)
          have hwrite := hwrites c hcm υs hυ
          have hl := hlensW c υs_a _ hυa hυi
          obtain ⟨Ω_a', hwrite_a, hlayout_a, hw'⟩ :=
            source_variants_branch ν₀ σ η himages hD hdecl hw hacc hυ
              (by simpa using hlenτ) (fun i hi hi' => hτ i hi (by simpa using hi'))
              hl (fun k hk hk' => hfieldsW c υs_a _ hυa hυi k hk hk') hb hwrite
          obtain ⟨E', ν', href, hi', hn', ha', hb', hv', hf', hk', hRk'⟩ := hbranch Ω_a' hwrite_a
          have hiso' : Env.UpIsolated Ξ_bc Γ_rt E' :=
            hiso.of_anchors_hidden (Refine.upConstraints_eq href)
              (fun _ h => (Refine.hidden_eq href).symm ▸ h)
              (fun p hp => (Refine.anchors_iff href hD p).mp hp)
          have hval' : BC.Env.ValidLifetimes Ξ_bc (E'.toBCWithSymbolicIds ν') := by
            have hvv := envAccess_validLifetimes hval hacc_a
            have hnew : (BC.Ty.cons T c us υs_a).ValidLifetimes Ξ_bc := by
              rw [BC.Ty.ValidLifetimes_cons]
              exact BC.Ty.ValidLifetimes_variants.mp hvv υs_a (BC.Variants.lookup_mem hυa)
            exact envLayout_validLifetimes hb'.symm (hwrite_a.allValid hval hnew)
          have hagree' : NamespaceAgrees (imported ∪ ∅) ν₀ ν' :=
            fun s hs => (ha' s hs).trans (hagree s hs)
          have hsubset : (Ωs c hcm).symbolicIds ⊆ Ω_s.symbolicIds := by
            refine envWrite_symbolicIds_subset hwrite ?_
            intro s hs
            apply envRead_symbolicIds_subset (envAccess_read hacc)
            rw [BC.Ty.mem_symbolicIds_variants]
            simp only [BC.Ty.symbolicIds] at hs
            obtain ⟨u, hu, hsu⟩ := ((mem_foldl_union BC.Ty.symbolicIds υs ∅ s).mp hs).resolve_left
              (Finset.notMem_empty s)
            exact ⟨υs, BC.Variants.lookup_mem hυ, u, hu, hsu⟩
          have hp' : PreparedSourceNamespace (imported.image ν₀)
              ((∅ : Finset SymbolicId).image ν₀) (Ωs c hcm) := by
            unfold PreparedSourceNamespace at hprepared ⊢
            exact hprepared.mono_left (Finset.union_subset_union hsubset (Finset.Subset.refl _))
          have hbsy : blockSymbolicIds b = ∅ :=
            Finset.subset_empty.mp ((constructor_branch_symbolicIds hget).trans hsymbols)
          have hbfixed : blockWithSymbolicIds ν₀ b = b := by
            apply checking_block_fixed
            intro s hs
            rw [hbsy] at hs
            exact (Finset.notMem_empty s hs).elim
          have hsmall : BC.Statement.blockRank b <
              BC.Statement.rank (BC.Statement.match p branches) :=
            BC.Statement.blockRank_lt_match_branch hget
          have hbody := hbodies c hcm υs hυ
          rw [hbeq, ← hbfixed] at hbody
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks b hsmall (Φ := Φ) hinj₀ hn' hagree' himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hp' hcons_c ht hty hf₀ hf₀_live hcs₀
              hsig hw' hcons hfrz hiso' hval' hi' (.inl (hb'.trans hlayout_a)) hv'
              (hsaved.trans (hf'.toOn _)) hbody hΦ (Env.TrackedUnexposed.refine_m258B href hP3)
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          have hfinal := SourceResult.recheck himported hroot
            (hresult.mono (hout c hcm υs hυ))
          have hst : EvalStmt D Δ Γ_rt E n
              ((BC.Statement.match p branches).subst σ) out := by
            rcases hshape with ⟨cons, αs', τs', vs, φ, rfl⟩ | ⟨τs', vs, V', rfl⟩
            · refine evalStmt_match_unhidden (branches := branches.map (BC.Block.subst σ))
                ?_ hplace ?_ (href.toRaw hD hinv) hebody (simInvariant_variantsValid hi')
              · simp only [BC.Statement.subst, substCtorBranches_eq_map]
              · exact BC.PartialMap.getElem?_map_of_getElem? hget
            · refine .matchVariants (branches := branches.map (BC.Block.subst σ))
                ?_ hplace ?_ (href.toRaw hD hinv) hebody (simInvariant_variantsValid hi')
              · simp only [BC.Statement.subst, substCtorBranches_eq_map]
              · exact BC.PartialMap.getElem?_map_of_getElem? hget
          exact sourceNoPrefix ⟨out, hst,
            hfinal.prepend (BC.LftCtx.ConservativeExt.frozenElimPreserved_refl _ _)
              subset_rfl subset_rfl hf' (.of_carry (fun _ => hk' _ _ fun _ => hL) (fun hP =>
              Env.TrackedUnexposed.refine_m258B href hP)
              (Env.NCarryR_m262B.of_anchorsEq_m262B
                (fun _ _ h => Env.TrackedUnexposed.refine_m258B href h)
                (Refine.anchors_iff href hD)) (.ofF_m342 hRk')
              ((Refine.synStep_m372B href hD).toCarry _))⟩
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | switch he | switchSymbolic he | loop he | call he | callPtr he => cases he
  | loop b =>
      cases n with
      | zero =>
          exact sourceNoPrefix ⟨.outOfFuel, .loopOutOfFuel rfl rfl rfl, _, hρ,
            trivial, trivial⟩
      | succ n' =>
          subst protectedSymbols
          have hbsy : blockSymbolicIds b = ∅ := Finset.subset_empty.mp hsymbols
          have hbfixed (η : SymbolicId → SymbolicId) : blockWithSymbolicIds η b = b := by
            apply checking_block_fixed
            intro s hs
            rw [hbsy] at hs
            exact (Finset.notMem_empty s hs).elim
          simp only [statementWithSymbolicIds, hbfixed] at hbc
          cases hbc with
          | loop he hle hsub hvalid hbody hloop hOut =>
              injection he with hb'
              subst hb'
              subst Out
              rename_i Ξf Ωf Out_b
              have hsigf : ∀ α ∈ f_d.lifetimes, α ∈ Ξf.frozen :=
                fun α ha => hle.2.1 α (hsig α ha)
              have hwf := envSubtype_wellFormed hD hsub hw
              obtain ⟨ρe, hρe, hsubSource, hsubActual, hp⟩ :=
                ht.subtype ν₀ imported ∅ Ξ Ω_s Ωf (E.toBCWithSymbolicIds ν)
                  hinj₀ himported hprepared hsig hw hsub (fun p hp => (hwf p hp).1.toLCv)
                  (actual_source_wellFormed hinv ν) hb
              have hleActual := ht.context Ξ Ξf hsig hle
              have hvalidActual := ht.valid ν₀ Ξf (Ωf.substSymbolicIds ρe) hinj₀
                (env_allValid_substSymbolicIds ρe hvalid)
              have hlive_f : (liftContext Γ_bc Ξf σ.applyLft).live ⊆ Γ_rt.live :=
                (BC.LftCtx.ConservativeExt.le_live_eq hleActual) ▸ hcons.live_sub
              set Γ_rt_f := Γ_rt.loopWiden (liftContext Γ_bc Ξf σ.applyLft) hlive_f
              have hwid := hcons.loop_widen hleActual
              have hle_rt : Γ_rt.Le Γ_rt_f := hwid.1
              have hcons_f : BC.LftCtx.ConservativeExt (liftContext Γ_bc Ξf σ.applyLft) Γ_rt_f :=
                hwid.2.1
              have hiso_f : Env.UpIsolated (liftContext Γ_bc Ξf σ.applyLft) Γ_rt_f E :=
                hiso.loop_widen hcons hleActual
              have hfrz_f : Γ_rt_f.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξf σ.applyLft).frozen := by
                change Γ_rt.frozen ∪ (liftContext Γ_bc Ξf σ.applyLft).frozen = _
                rw [hfrz, Finset.union_assoc]
                congr 1
                exact Finset.union_eq_right.mpr hleActual.2.1
              have hfep_f : BC.LftCtx.FrozenElimPreserved Ξ_bc Γ_rt
                  (liftContext Γ_bc Ξf σ.applyLft) Γ_rt_f :=
                BC.LftCtx.ConservativeExt.frozenElimPreserved_loop_widen hcons hleActual
              have hvalidActual_cur : BC.Env.ValidLifetimes Ξ_bc
                  (instantiateEnvWithSymbolicIds ν₀ σ (Ωf.substSymbolicIds ρe)) := by
                have hlv := BC.LftCtx.ConservativeExt.le_live_eq hleActual
                intro x τ hm
                exact BC.Ty.ValidLifetimes.monoLive
                  (fun a h => by change a ∈ Ξ_bc.live; rw [hlv]; exact h) (hvalidActual x τ hm)
              have hsub_rt : BC.Env.Subtype D Δ.toBC Γ_rt (E.toBCWithSymbolicIds ν)
                  (instantiateEnvWithSymbolicIds ν₀ σ (Ωf.substSymbolicIds ρe)) := by
                rw [BC.Env.Subtype.iff_forall₂] at hsubActual ⊢
                have hw_e := actual_source_wellFormed hinv ν
                obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hsubActual
                refine List.forall₂_iff_get.mpr ⟨hlen, fun k hk1 hk2 => ?_⟩
                obtain ⟨hnm, hsk⟩ := hget k hk1 hk2
                have hw1 := hw_e _ (List.getElem_mem hk1)
                have hw2 := (hsk.wellFormedL_iff hD hw1.1).mp hw1.2
                have hc2 := (hsk.closed_iff hD).mp hw1.1
                have hv1 := hval _ _ (List.getElem_mem hk1)
                have hv2 := hvalidActual_cur _ _ (List.getElem_mem hk2)
                exact ⟨hnm, hcons.subtype_forward hD hw1.2 hw1.1 hw2 hc2 hsk
                  (fun z hz hm => (Finset.mem_sdiff.mp hz).2 (BC.Ty.lifetimes_allLive hv1 z hm))
                  (fun z hz hm => (Finset.mem_sdiff.mp hz).2 (BC.Ty.lifetimes_allLive hv2 z hm))
                  (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)⟩
              have hout_bc : ∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings →
                  ∀ a ∈ v.toBC.lifetimes, a ∈ (liftContext Γ_bc Ξf σ.applyLft).live := by
                intro x v hm a ha
                have h1 := outer_validBC_of_frameTransportOn hsaved ht.savedValidBC x v hm a ha
                exact hleActual.1 a ((liftContext_live _ _ _ _).mpr (.inl h1))
              have hup_f_loop : ∀ c ∈ E.upConstraints, ∀ β,
                  BC.LftLe Γ_rt_f (some c.longer) (some β) →
                  (∀ x τ, (x, τ) ∈ (instantiateEnvWithSymbolicIds ν₀ σ (Ωf.substSymbolicIds ρe)).bindings →
                    β ∉ τ.lifetimes) ∧
                  (∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings → β ∉ v.toBC.lifetimes) := by
                intro c hc β hle'
                refine ⟨hiso_f.hup_r' hvalidActual c hc β hle', fun x v hm hβ => ?_⟩
                exact hiso_f.target_isolated c hc β (hout_bc x v hm β hβ) hle'
              obtain ⟨E₁, ν₁, hentry, hi₁, hn₁, ha₁, hb₁, hv₁, hf₁, hk₁⟩ :=
                source_loop_entry (imported ∪ ∅) hinv hinj hv hle_rt hsub_rt
                  (hcons_f.validLifetimes_env hvalidActual)
                  (hiso.hup_r' hvalidActual_cur) hup_f_loop
              have hiso₁ : Env.UpIsolated (liftContext Γ_bc Ξf σ.applyLft) Γ_rt_f E₁ :=
                hiso_f.of_anchors_hidden hentry.2
                  (fun _ h => (EnvSubtype.hidden_eq hentry).symm ▸ h)
                  (fun p hp => (EnvSubtype.anchors_eq hentry) ▸ hp)
              have hval₁ : BC.Env.ValidLifetimes (liftContext Γ_bc Ξf σ.applyLft)
                  (E₁.toBCWithSymbolicIds ν₁) := hb₁.symm ▸ hvalidActual
              have hcs_f : ∀ d ∈ Γ₀.constraints, BC.LftLe Γ_rt_f (some d.shorter) (some d.longer) :=
                fun d hd => hle_rt.2.2 d.shorter d.longer (hcs₀ d hd)
              have hagree₁ : NamespaceAgrees (imported ∪ ∅) ν₀ ν₁ :=
                fun s hs => (ha₁ s hs).trans (hagree s hs)
              have hwρe := env_wellFormed_substSymbolicIds ρe hwf
              obtain ⟨C, hbodyρ, hC⟩ := (renamedCheckingBodyMap ρe hD hρe.1).block
                hD hbody hbsy hsigf hwf (Ωf.substSymbolicIds ρe) hwρe (.refl _)
              simp only [id_eq, hbfixed] at hbodyρ
              rw [← hbfixed ν₀] at hbodyρ
              obtain ⟨hstmtLower, hblockLower⟩ := hLower n' (by omega)
              obtain ⟨out, hebody, hresult⟩ := hblockLower b (Φ := Φ) hinj₀ hn₁ hagree₁ himported
                (by simp only [hbsy, Finset.empty_subset]) rfl hp hcons_c ht hty hf₀ hf₀_live hcs_f
                hsigf hwρe hcons_f hfrz_f hiso₁ hval₁ hi₁
                (.inl (hb₁ ▸ BC.Env.LayoutEquivalent.refl _)) hv₁
                (hsaved.trans (hf₁.toOn _)) hbodyρ hΦ ((hk₁.1 _ _).2 hP3)
              have hresult₀ := SourceResult.of_checkingFamily saved hD ht.closed hinj₀ hρe.1 hC hresult
              have hroot := prepareCheckingMap_prepared hprepared
              simp only [Finset.image_empty, Finset.union_empty] at hroot
              have hdiff_f : Γ_rt.frozen \ Ξ_bc.live ⊆
                  Γ_rt_f.frozen \ (liftContext Γ_bc Ξf σ.applyLft).live := by
                rw [BC.LftCtx.ConservativeExt.le_live_eq hleActual]
                intro a ha
                obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp ha
                exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h1, h2⟩
              cases hlift : out.lift with
              | some out' =>
                  have hfinal := SourceResult.recheck himported hroot (hresult₀.lift hlift)
                  refine sourceNoPrefix ⟨out', .loopExit ?_ rfl hle_rt hentry
                    hi₁.core.wellFormedAndLive.allLive hebody hlift
                    (Env.VariantsValid.of_hidden hi₁.core.wellFormedAndLive.allLive
                      hi₁.hiddenWf.2.2.1),
                    hfinal.prepend hfep_f hleActual.2.1 hdiff_f hf₁ ⟨fun _ hP =>
                      ⟨(hk₁.1 _ _).1, (hk₁.1 _ _).2 hP⟩,
                      hk₁.2.1 _, .ofF_m342 hk₁.2.2.1, hk₁.2.2.2 _⟩⟩
                  simp only [BC.Statement.subst]
              | none =>
                  cases out with
                  | abort => cases hlift
                  | outOfFuel => cases hlift
                  | state r Γ_rt_o Eo =>
                      obtain ⟨ρh, hρh, hisim, hframe⟩ := hresult₀
                      obtain ⟨hi_o, Ξ_bc_o, μ, hcons_o, hfep_o, hfrz_o, hfrz_sub_o, hiso_o,
                        hval_o, hμ, hag, o, hmem, hrel, hgood⟩ := hisim
                      cases o with
                      | state rs Ξs Ωs =>
                          obtain ⟨hr', hΞ, hΩ⟩ := hrel
                          subst rs
                          subst Ξ_bc_o
                          obtain ⟨hsig', hw', hp'⟩ := hgood r Ξs Ωs rfl
                          cases r with
                          | unit => exact ((hloop _ _ _ hmem).1 rfl).elim
                          | «return» => cases hlift
                          | «break» k =>
                              cases k with
                              | zero => cases hlift
                              | succ k => cases hlift
                          | «continue» k =>
                              cases k with
                              | succ k => cases hlift
                              | zero =>
                                  obtain ⟨hleBack, hsubBack⟩ := (hloop _ _ _ hmem).2 rfl
                                  have hloop_st : BC.EvalStmt D f_d.tyVarCtx Ξs Ωs (.loop b)
                                      {q | ∃ p ∈ Out_b, p.lift = some q} :=
                                    .loop rfl hleBack hsubBack hvalid hbody hloop rfl
                                  have hwρh := env_wellFormed_substSymbolicIds ρh hw'
                                  obtain ⟨Cloop, hloopρ, hCloop⟩ :=
                                    (renamedCheckingBodyMap ρh hD hρh.1).statement hD
                                      hloop_st (by simpa only [statementSymbolicIds] using hbsy) hsig' hw'
                                      (Ωs.substSymbolicIds ρh) hwρh (.refl _)
                                  simp only [id_eq, statementWithSymbolicIds, hbfixed] at hloopρ
                                  have hcheck : BC.EvalStmt D f_d.tyVarCtx Ξs
                                      (Ωs.substSymbolicIds ρh) (statementWithSymbolicIds ν₀ (.loop b)) Cloop := by
                                    simpa only [statementWithSymbolicIds, hbfixed] using hloopρ
                                  have hcs_o : ∀ d ∈ Γ₀.constraints,
                                      BC.LftLe Γ_rt_o (some d.shorter) (some d.longer) := by
                                    have hk_body := EvalBlock.keepsFrozen hebody
                                    intro d hd
                                    exact hk_body.2 d.shorter d.longer
                                      (hfrz_f.symm ▸ Finset.mem_union_left _
                                        (hf₀_live (Γ₀.liveValid d hd).1))
                                      (hfrz_f.symm ▸ Finset.mem_union_left _
                                        (hf₀_live (Γ₀.liveValid d hd).2))
                                      (hcs_f d hd)
                                  obtain ⟨Γ_rt₀', E₀', out', -, hE₀', heloop, hloopResult⟩ :=
                                    hstmtLower (.loop b) (Φ := Φ) hinj₀ hμ hag himported
                                      (by simpa only [statementSymbolicIds, hbsy] using
                                        (Finset.empty_subset ∅ : (∅ : Finset SymbolicId) ⊆ ∅))
                                      rfl hp' hcons_c ht hty hf₀ hf₀_live hcs_o hsig' hwρh
                                      hcons_o hfrz_o hiso_o hval_o hi_o
                                      (hΩ.resolve_right fun h => nomatch h.1) hframe.2.1
                                      ((hsaved.trans (hf₁.toOn _)).trans hframe.1) hcheck hΦ
                                      (hframe.2.2.1 hΦ ((hk₁.1 _ _).2 hP3)).2
                                  obtain ⟨hΓ_loop_eq, hE_loop_eq⟩ := hE₀' ⟨fun _ _ h => (nomatch h),
                                    fun _ _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                                  rw [hΓ_loop_eq, hE_loop_eq] at heloop
                                  have hfinal := SourceResult.recheck himported hroot
                                    (SourceResult.of_checkingFamily saved hD ht.closed hinj₀ hρh.1
                                      hCloop hloopResult)
                                  have hdiff_o : Γ_rt_f.frozen \ (liftContext Γ_bc Ξf σ.applyLft).live ⊆
                                      Γ_rt_o.frozen \ (liftContext Γ_bc Ξs σ.applyLft).live :=
                                    frozen_sdiff_liftContext_subset_off ht hsigf hfrz_f hfrz_o
                                  have hfep_all : BC.LftCtx.FrozenElimPreserved Ξ_bc Γ_rt
                                      (liftContext Γ_bc Ξs σ.applyLft) Γ_rt_o :=
                                    BC.LftCtx.ConservativeExt.frozenElimPreserved_trans
                                      hfep_f hfep_o hleActual.2.1 hdiff_f
                                  have hdiff_all : Γ_rt.frozen \ Ξ_bc.live ⊆
                                      Γ_rt_o.frozen \ (liftContext Γ_bc Ξs σ.applyLft).live :=
                                    hdiff_f.trans hdiff_o
                                  refine sourceNoPrefix ⟨out', .loopContinue ?_ rfl hle_rt
                                    hentry hi₁.core.wellFormedAndLive.allLive hebody heloop
                                    (Env.VariantsValid.of_hidden
                                      hi₁.core.wellFormedAndLive.allLive hi₁.hiddenWf.2.2.1),
                                    hfinal.prependOn hfep_all
                                      (Finset.Subset.trans hleActual.2.1 hfrz_sub_o)
                                      hdiff_all ((hf₁.toOn _).trans hframe.1)
                                      (OutcomeCarry.trans ⟨fun _ hP =>
                                        ⟨(hk₁.1 _ _).1, (hk₁.1 _ _).2 hP⟩,
                                        hk₁.2.1 _, .ofF_m342 hk₁.2.2.1, hk₁.2.2.2 _⟩
                                        hframe.2.2)⟩
                                  simp only [BC.Statement.subst]
          | assign he | abort he | nop he | «return» he | «break» he | «continue» he
          | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he
          | call he | callPtr he =>
              cases he
  | call p f αs τs ops =>
      have hsempty : statementSymbolicIds (.call p f αs τs ops) = ∅ :=
        Finset.subset_empty.mp (hprotectedEmpty ▸ hsymbols)
      have hsyntax (η : SymbolicId → SymbolicId) :
          statementWithSymbolicIds η (.call p f αs τs ops) = .call p f αs τs ops := by
        apply checking_statement_fixed
        intro s hs
        rw [hsempty] at hs
        exact (Finset.notMem_empty s hs).elim
      rw [hsyntax ν₀] at hbc
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbolicIds ν) (.call p f αs τs ops) Out hinj₀ himported rfl
        (by rw [hsempty]; exact Finset.empty_subset _) hprotectedEmpty hprepared hbc hsig hw
        (actual_source_wellFormed hinv ν) hb
      rw [hsyntax ρ, source_call_namespace
        (fun s hs => hagree s (Finset.mem_union_left _ hs)) himported
        (source_call_arguments_wellFormed hbc) hsempty] at htarget
      have hf : Γ₀.frozen ⊆ Γ_rt.frozen := fun α ha => hL (hf₀ ha)
      simp only [BC.Statement.subst] at htarget ⊢
      have hτsym : ∀ τ ∈ τs.map (BC.Ty.subst σ), τ.symbolicIds = ∅ := by
        have hs₀ := hsempty
        simp only [statementSymbolicIds, Finset.union_eq_empty] at hs₀
        intro τ hτ
        obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
        exact value_subst_symbolicIds_empty ht.argsSymbolFree
          (((BC.Tys.foldl_symbolicIds_eq_empty τs ∅).mp hs₀.1).2 τ₀ h₀)
      obtain ⟨E', hrE, hinv', hL', hP', hto, hhid, hanc, hout, hvarT, hN', hupE, hR'⟩ :=
        hinv.callRealize_m106I
      have himg : E'.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
        simp only [Env.toBCWithSymbolicIds, hto]
      rw [← himg] at htarget
      have hiso' : Env.UpIsolated Ξ_bc Γ_rt E' :=
        hiso.of_anchors_hidden hupE (fun _ h => hhid ▸ h) (fun _ h => hanc ▸ h)
      have hval' : BC.Env.ValidLifetimes Ξ_bc (E'.toBCWithSymbolicIds ν) := himg.symm ▸ hval
      have hout_bc : ∀ x v, (BC.Binder.named x, v) ∈ E'.outFrames.bindings →
          ∀ a ∈ v.toBC.lifetimes, a ∈ Ξ_bc.live := fun x v hm a ha => by
        rw [hout] at hm
        exact (liftContext_live _ _ _ _).mpr (.inl
          (outer_validBC_of_frameTransportOn hsaved ht.savedValidBC x v hm a ha))
      obtain ⟨out, he, hcallRes, hframe, -⟩ :=
        hcall (fun m hm => SourceBlockLayoutAt.exact (hLower m hm).2)
          (Φ := fun k => Φ k ∪ (Γ_rt.frozen \ Γ_l.live))
          (protectedSymbols := imported ∪ protectedSymbols)
          hinj hτsym hty hf (fun a ha => Γ_rt.frozenLive (hL (hf₀_live ha))) hcs₀
          hcons hiso' hval' hout_bc hinv'
          ⟨hL', hP', Env.CallReady.ofPass_m407B hinv' hN', hR'⟩
          (hvarT Γ₀ hv) htarget
          (fun k => (hΦ k).trans Finset.subset_union_left)
          (hP3.of_outFrames_eq hout).liftExempt_m262B
      have hsim₀ : Outcome.SimFromNs D Δ Γ_l.live Ξ_bc Γ_rt ν₀ (imported ∪ protectedSymbols) C out := by
        have h1 := hcallRes.toSimFromNs hfrz
        cases out with
        | outOfFuel => trivial
        | abort => trivial
        | state r Ξ' E'' =>
            obtain ⟨hi', Γ'_bc, ν', hcons', hfep', hfrz', hfrz_sub', hiso'', hval'', hn', ha', hm⟩ := h1
            exact ⟨hi', Γ'_bc, ν', hcons', hfep', hfrz', hfrz_sub', hiso'', hval'', hn',
              fun s hs => (ha' s hs).trans (hagree s hs), hm⟩
      have hft : FrameTransport E.outFrames E'.outFrames := by
        rw [hout]
        exact FrameTransport.refl _
      exact ⟨Γ_rt, E', out, hrE, fun h => absurd rfl (h.2.1 _ _ _ _ _), he,
        (SourceResult.of_sim hρ hsim₀ hC (hframe.unlift_m239B hL)).prepend
          (BC.LftCtx.ConservativeExt.frozenElimPreserved_refl _ _) subset_rfl subset_rfl hft
          (OutcomeCarry.of_outFrames (fun _ => Env.KillCarry.of_outFrames_eq hout
            (fun a ha => hhid ▸ ha) (fun q hq => hanc ▸ hq)
            (Env.hctx_up_of_sub (by rw [hupE])
              (fun x hx => .inl (by rw [hhid]; exact hx))
              (fun _ _ hl hnh => ⟨hl, fun h => hnh (by rw [hhid] at h; exact h)⟩))) hout
            (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
              fun p => by rw [hanc])
            (.ofF_m342 fun _ => Env.RCarryF_m297A.of_hidAnc_m342 hout (fun a => by rw [hhid])
              (fun p => by rw [hanc]) hupE)
            (Env.SynCarry_m372B.of_outFramesIff_m372B hout (fun a => by rw [hhid])
              fun p => by rw [hanc]))⟩
  | callPtr p op αs ops =>
      have hsempty : statementSymbolicIds (.callPtr p op αs ops) = ∅ := by
        simp [statementSymbolicIds, operandSymbolicIds_empty]
      have hsyntax (η : SymbolicId → SymbolicId) :
          statementWithSymbolicIds η (.callPtr p op αs ops) = .callPtr p op αs ops := by
        apply checking_statement_fixed
        intro s hs
        rw [hsempty] at hs
        exact (Finset.notMem_empty s hs).elim
      rw [hsyntax ν₀] at hbc
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbolicIds ν) (.callPtr p op αs ops) Out hinj₀ himported rfl
        (by rw [hsempty]; exact Finset.empty_subset _) hprotectedEmpty hprepared hbc hsig hw
        (actual_source_wellFormed hinv ν) hb
      have hoperand : instantiateOperandWithSymbolicIds ν₀ σ = BC.Operand.subst σ :=
        funext (instantiateOperandWithSymbolicIds_eq_subst ν₀ σ)
      rw [hsyntax ρ] at htarget
      simp only [instantiateStatementWithSymbolicIds, hoperand] at htarget
      have hf : Γ₀.frozen ⊆ Γ_rt.frozen := fun α ha => hL (hf₀ ha)
      simp only [BC.Statement.subst]
      obtain ⟨E', hrE, hinv', hL', hP', hto, hhid, hanc, hout, hvarT, hN', hupE, hR'⟩ :=
        hinv.callRealize_m106I
      have himg : E'.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
        simp only [Env.toBCWithSymbolicIds, hto]
      rw [← himg] at htarget
      have hiso' : Env.UpIsolated Ξ_bc Γ_rt E' :=
        hiso.of_anchors_hidden hupE (fun _ h => hhid ▸ h) (fun _ h => hanc ▸ h)
      have hval' : BC.Env.ValidLifetimes Ξ_bc (E'.toBCWithSymbolicIds ν) := himg.symm ▸ hval
      have hout_bc : ∀ x v, (BC.Binder.named x, v) ∈ E'.outFrames.bindings →
          ∀ a ∈ v.toBC.lifetimes, a ∈ Ξ_bc.live := fun x v hm a ha => by
        rw [hout] at hm
        exact (liftContext_live _ _ _ _).mpr (.inl
          (outer_validBC_of_frameTransportOn hsaved ht.savedValidBC x v hm a ha))
      obtain ⟨out, he, hcallRes, hframe⟩ :=
        callPtr_frozen_induction_step hcall
          (fun m hm => SourceBlockLayoutAt.exact (hLower m hm).2)
          (Φ := fun k => Φ k ∪ (Γ_rt.frozen \ Γ_l.live))
          (protectedSymbols := imported ∪ protectedSymbols)
          hinj hty hf (fun a ha => Γ_rt.frozenLive (hL (hf₀_live ha))) hcs₀
          hcons hiso' hval' hout_bc hinv'
          ⟨hL', hP', Env.CallReady.ofPass_m407B hinv' hN', hR'⟩
          (hvarT Γ₀ hv) htarget
          (fun k => (hΦ k).trans Finset.subset_union_left)
          (hP3.of_outFrames_eq hout).liftExempt_m262B
      have hsim₀ : Outcome.SimFromNs D Δ Γ_l.live Ξ_bc Γ_rt ν₀ (imported ∪ protectedSymbols) C out := by
        have h1 := hcallRes.toSimFromNs hfrz
        cases out with
        | outOfFuel => trivial
        | abort => trivial
        | state r Ξ' E'' =>
            obtain ⟨hi', Γ'_bc, ν', hcons', hfep', hfrz', hfrz_sub', hiso'', hval'', hn', ha', hm⟩ := h1
            exact ⟨hi', Γ'_bc, ν', hcons', hfep', hfrz', hfrz_sub', hiso'', hval'', hn',
              fun s hs => (ha' s hs).trans (hagree s hs), hm⟩
      have hft : FrameTransport E.outFrames E'.outFrames := by
        rw [hout]
        exact FrameTransport.refl _
      exact ⟨Γ_rt, E', out, hrE, fun h => absurd rfl (h.2.2 _ _ _ _), he,
        (SourceResult.of_sim hρ hsim₀ hC (hframe.unlift_m239B hL)).prepend
          (BC.LftCtx.ConservativeExt.frozenElimPreserved_refl _ _) subset_rfl subset_rfl hft
          (OutcomeCarry.of_outFrames (fun _ => Env.KillCarry.of_outFrames_eq hout
            (fun a ha => hhid ▸ ha) (fun q hq => hanc ▸ hq)
            (Env.hctx_up_of_sub (by rw [hupE])
              (fun x hx => .inl (by rw [hhid]; exact hx))
              (fun _ _ hl hnh => ⟨hl, fun h => hnh (by rw [hhid] at h; exact h)⟩))) hout
            (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
              fun p => by rw [hanc])
            (.ofF_m342 fun _ => Env.RCarryF_m297A.of_hidAnc_m342 hout (fun a => by rw [hhid])
              (fun p => by rw [hanc]) hupE)
            (Env.SynCarry_m372B.of_outFramesIff_m372B hout (fun a => by rw [hhid])
              fun p => by rw [hanc]))⟩

/-- A pending subtyping of the actual environment is realized by a `Reorg-Subtype` step,
    after which the actual environment is layout equivalent to the target again. -/
private theorem source_pending_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Ξ_bc Γ_rt : BC.LftCtx}
    {E : Env} {ν : SymbolicId → SymbolicId} {Ω_t : BC.Env}
    (S : Finset SymbolicId) (hD : D.WellFormed)
    (hcons : BC.LftCtx.ConservativeExt Ξ_bc Γ_rt)
    (hiso : Env.UpIsolated Ξ_bc Γ_rt E)
    (hval : BC.Env.ValidLifetimes Ξ_bc (E.toBCWithSymbolicIds ν))
    (hout_bc : ∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Ξ_bc.live)
    (hi : Env.SimInvariant D Δ Γ_rt [] E)
    (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) Ω_t ∨
      EnvPendingLayout D Δ.toBC Ξ_bc (E.toBCWithSymbolicIds ν) Ω_t) :
    ∃ E' ν', Reorg D Δ Γ_rt E Γ_rt E' ∧ Env.SimInvariant D Δ Γ_rt [] E' ∧
      Env.UpIsolated Ξ_bc Γ_rt E' ∧
      BC.Env.ValidLifetimes Ξ_bc (E'.toBCWithSymbolicIds ν') ∧
      Function.Injective ν' ∧ NamespaceAgrees S ν ν' ∧
      BC.Env.LayoutEquivalent D (E'.toBCWithSymbolicIds ν') Ω_t ∧
      (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport E.outFrames E'.outFrames ∧ (∀ L Φ, Env.KillCarry D Δ L Φ Γ_rt E Γ_rt E' ∧
        (Env.TrackedUnexposed D L Φ E → Env.TrackedUnexposed D L Φ E')) ∧
      (∀ F, Env.NCarryR_m262B D F E E') ∧
      (∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ_rt E Γ_rt E') ∧
      ∀ F, Env.SynCarry_m372B F E E' := by
  rcases h with h | ⟨Ω_m, hsub, hvalid, -, hl⟩
  · exact ⟨E, ν, .refl, hi, hiso, hval, hν, fun _ _ => rfl, h, hv, .refl _,
      fun _ _ => ⟨.refl _ _, id⟩, fun _ => .refl _ _, fun _ => .refl _ _, fun _ => .refl _ _⟩
  · have hval_m : BC.Env.ValidLifetimes Ξ_bc Ω_m := hvalid hval
    have hsub_rt : BC.Env.Subtype D Δ.toBC Γ_rt (E.toBCWithSymbolicIds ν) Ω_m := by
      rw [BC.Env.Subtype.iff_forall₂] at hsub ⊢
      have hw_e := actual_source_wellFormed hi ν
      obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hsub
      refine List.forall₂_iff_get.mpr ⟨hlen, fun k hk1 hk2 => ?_⟩
      obtain ⟨hnm, hsk⟩ := hget k hk1 hk2
      have hw1 := hw_e _ (List.getElem_mem hk1)
      have hw2 := (hsk.wellFormedL_iff hD hw1.1).mp hw1.2
      have hc2 := (hsk.closed_iff hD).mp hw1.1
      have hv1 := hval _ _ (List.getElem_mem hk1)
      have hv2 := hval_m _ _ (List.getElem_mem hk2)
      exact ⟨hnm, hcons.subtype_forward hD hw1.2 hw1.1 hw2 hc2 hsk
        (fun z hz hm => (Finset.mem_sdiff.mp hz).2 (BC.Ty.lifetimes_allLive hv1 z hm))
        (fun z hz hm => (Finset.mem_sdiff.mp hz).2 (BC.Ty.lifetimes_allLive hv2 z hm))
        (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)⟩
    have hup_m : ∀ c ∈ E.upConstraints, ∀ β, BC.LftLe Γ_rt (some c.longer) (some β) →
        (∀ x τ, (x, τ) ∈ Ω_m.bindings → β ∉ τ.lifetimes) ∧
        (∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings → β ∉ v.toBC.lifetimes) :=
      fun c hc β hle' => ⟨hiso.hup_r' hval_m c hc β hle', fun x v hm hβ =>
        hiso.target_isolated c hc β (hout_bc x v hm β hβ) hle'⟩
    obtain ⟨E', ν', hs, hi', hν', ha, hb, hv', hf, hk⟩ :=
      source_loop_entry S hi hν hv ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩ hsub_rt
        (hcons.validLifetimes_env hval_m) (hiso.hup_r' hval_m) hup_m
    have hiso' : Env.UpIsolated Ξ_bc Γ_rt E' :=
      hiso.of_anchors_hidden hs.2
        (fun _ h => (EnvSubtype.hidden_eq hs).symm ▸ h)
        (fun p hp => (EnvSubtype.anchors_eq hs) ▸ hp)
    refine ⟨E', ν', .single (.subtype rfl hs hi'.core.wellFormedAndLive.allLive
      (Env.VariantsValid.of_hidden hi'.core.wellFormedAndLive.allLive hi'.hiddenWf.2.2.1)), hi',
      hiso', hb.symm ▸ hval_m, hν', ha, ?_, hv', hf, hk⟩
    rw [hb]
    exact hl

/-- The source block chooses a prepared reorganization before its head; a pending
    subtyping left by the previous statement is realized first. -/
private theorem source_block_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n : Nat}
    (hD : D.WellFormed)
    (b : BC.Block)
    (hStatements : ∀ s : BC.Statement, BC.Statement.rank s < BC.Statement.blockRank b →
      SourceStatementLayoutFor D Δ Γ₀ n s)
    (hBlocks : ∀ tail : BC.Block, BC.Statement.blockRank tail < BC.Statement.blockRank b →
      SourceBlockLayoutFor D Δ Γ₀ n tail) : SourceBlockLayoutFor D Δ Γ₀ n b := by
  intro Γ_bc Γ_l Γ_rt Ξ Φ f_d σ saved E₀ ν₀ ν imported protectedSymbols Ω_s Out
    hinj₀ hinj hagree himported hsymbols hprotectedEmpty hprepared hcons_c ht hty hf₀ hf₀_live hcs₀
    hsig hw hcons hfrz hiso₀ hval₀ hinv₀ hb₀ hv₀ hsaved₀ hbc hΦ hP3₀
  set Ξ_bc : BC.LftCtx := liftContext Γ_bc Ξ σ.applyLft with hΞ_bc_def
  have hL : Γ_l.live ⊆ Γ_rt.frozen := by rw [hfrz]; exact Finset.subset_union_left
  have hout_bc₀ : ∀ x v, (BC.Binder.named x, v) ∈ E₀.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Ξ_bc.live := fun x v hm a ha =>
    (liftContext_live _ _ _ _).mpr (.inl
      (outer_validBC_of_frameTransportOn hsaved₀ ht.savedValidBC x v hm a ha))
  obtain ⟨E, ν', hpre, hinv, hiso, hval, hinj', hagree', hb, hv, hfpre, hkpre⟩ :=
    source_pending_realization (imported ∪ protectedSymbols) hD hcons hiso₀ hval₀ hout_bc₀
      hinv₀ hinj hv₀ hb₀
  have hagreeE : NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν' :=
    fun s hs => (hagree' s hs).trans (hagree s hs)
  have hsaved : FrameTransportOn Γ_l.live saved E.outFrames := hsaved₀.trans (hfpre.toOn _)
  have hP3 : Env.TrackedUnexposed D (fun _ => Γ_l.live) Φ E := (hkpre.1 _ _).2 hP3₀
  suffices hcore : ∃ out,
      EvalBlock D Δ Γ_rt E n (BC.Block.subst σ b) out ∧
      SourceResult D Δ Γ₀ Φ Γ_bc Γ_l f_d σ ν₀ imported protectedSymbols Ω_s.symbolicIds
        Ξ_bc Γ_rt E Out out by
    obtain ⟨out, he, hresult⟩ := hcore
    exact ⟨out, evalBlock_prepend_reorg hpre he,
      hresult.prepend (BC.LftCtx.ConservativeExt.frozenElimPreserved_refl _ _)
        subset_rfl subset_rfl hfpre ⟨fun _ hP => ⟨(hkpre.1 _ _).1, (hkpre.1 _ _).2 hP⟩,
          hkpre.2.1 _, .ofF_m342 hkpre.2.2.1, hkpre.2.2.2 _⟩⟩
  clear hinv₀ hb₀ hv₀ hsaved₀ hagree' hagree hinj hP3₀ hiso₀ hval₀ hout_bc₀
  cases b with
  | nil =>
      cases hbc with
      | empty he hreorg hOut =>
          subst Out
          rename_i Ξ' Ω'
          obtain ⟨ρ, hρ, hsource, hchecking,
            ⟨Ω_a', hactual, hlayout, Γ'_rt, E', ν', hr, hi', hcons', hfrz', hfep', hiso', hval',
              hinj', hagree', hb', hv', hf', hk', hN', hR', hS'⟩,
            hs', hw', hp'⟩ :=
            ht.reorg ν₀ ν' imported protectedSymbols Ξ Ξ' Ω_s Ω' Γ_rt E hinj₀ hinj' hagreeE
              himported hprepared hprotectedEmpty hsig hw hcons hfrz hiso hval hinv hb hv hsaved
              hreorg
          have hresult := hlayout
          rw [← hb'] at hresult
          have hfrz_bc_reorg : (liftContext Γ_bc Ξ' σ.applyLft).frozen = Ξ_bc.frozen := by
            change Γ_bc.live ∪ Ξ'.frozen.image σ.applyLft = Γ_bc.live ∪ Ξ.frozen.image σ.applyLft
            rw [reorg_frozen_eq hreorg]
          have hfrz_rt' : Γ'_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ' σ.applyLft).frozen := by
            rw [hfrz', hfrz, hfrz_bc_reorg]
          have hdiff' : Γ_rt.frozen \ Ξ_bc.live ⊆
              Γ'_rt.frozen \ (liftContext Γ_bc Ξ' σ.applyLft).live :=
            frozen_sdiff_liftContext_subset_off ht hsig hfrz hfrz_rt'
          exact ⟨_, .empty rfl hr rfl,
            (source_state_result hρ hinj' hagree' hp' hcons' hfrz_rt' hiso' (hb'.symm ▸ hval') hi'
              hresult hv' (Set.mem_singleton _) hs' hw').prependOn hfep' (by rw [hfrz_bc_reorg])
              hdiff' (hf'.mono hL) (.of_prepared hk' hN' hR' hS' hL)⟩
      | seq he => cases he
  | cons s tail =>
      subst protectedSymbols
      have hs : statementSymbolicIds s = ∅ := Finset.subset_empty.mp
        (Finset.Subset.trans Finset.subset_union_left hsymbols)
      have hbsy : blockSymbolicIds tail = ∅ := Finset.subset_empty.mp
        (Finset.Subset.trans Finset.subset_union_right hsymbols)
      have hsfixed (η : SymbolicId → SymbolicId) : statementWithSymbolicIds η s = s := by
        apply checking_statement_fixed
        intro t ht
        rw [hs] at ht
        exact (Finset.notMem_empty t ht).elim
      have hbfixed (η : SymbolicId → SymbolicId) : blockWithSymbolicIds η tail = tail := by
        apply checking_block_fixed
        intro t ht
        rw [hbsy] at ht
        exact (Finset.notMem_empty t ht).elim
      simp only [blockWithSymbolicIds, hsfixed, hbfixed] at hbc
      cases hbc with
      | empty he => cases he
      | seq he hreorg hhead htail hexit hOut =>
          injection he with heS heT
          subst heS
          subst heT
          subst Out
          rename_i Ξ₁ Ω₁ Out_s cont
          obtain ⟨ρ, hρ, hsource, hchecking,
            ⟨Ω_a', hactual, hlayout, Γ₁_rt, E₁, ν₁, hr, hi₁, hcons₁, hfrz₁, hfep₁, hiso₁, hval₁,
              hn₁, ha₁, hb₁, hv₁, hf₁, hk₁, hN₁, hR₁, hS₁⟩,
            hs₁, hw₁, hp₁⟩ :=
            ht.reorg ν₀ ν' imported ∅ _ _ _ _ Γ_rt E hinj₀ hinj' hagreeE
              himported hprepared rfl hsig hw hcons hfrz hiso hval hinv hb hv hsaved hreorg
          rw [← hb₁] at hlayout hval₁
          have hfrz_bc₁ : (liftContext Γ_bc Ξ₁ σ.applyLft).frozen = Ξ_bc.frozen := by
            change Γ_bc.live ∪ Ξ₁.frozen.image σ.applyLft = Γ_bc.live ∪ Ξ.frozen.image σ.applyLft
            rw [reorg_frozen_eq hreorg]
          have hfrz_rt₁ : Γ₁_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ₁ σ.applyLft).frozen := by
            rw [hfrz₁, hfrz, hfrz_bc₁]
          have hdiff₁ : Γ_rt.frozen \ Ξ_bc.live ⊆
              Γ₁_rt.frozen \ (liftContext Γ_bc Ξ₁ σ.applyLft).live :=
            frozen_sdiff_liftContext_subset_off ht hsig hfrz hfrz_rt₁
          have hcs₁ : ∀ d ∈ Γ₀.constraints, BC.LftLe Γ₁_rt (some d.shorter) (some d.longer) := by
            have hk_r := Reorg.keepsFrozen hr
            intro d hd
            exact hk_r.2 d.shorter d.longer
              (hL (hf₀_live (Γ₀.liveValid d hd).1))
              (hL (hf₀_live (Γ₀.liveValid d hd).2)) (hcs₀ d hd)
          have hwρ := env_wellFormed_substSymbolicIds ρ hw₁
          obtain ⟨C, hheadρ, hC⟩ := (renamedCheckingBodyMap ρ hD hρ.1).statement
            hD hhead hs hs₁ hw₁ (Ω₁.substSymbolicIds ρ) hwρ (.refl _)
          simp only [id_eq, hsfixed] at hheadρ
          rw [← hsfixed ν₀] at hheadρ
          obtain ⟨Γ₂_rt, E₂, out, hr₂, -, hehead, hresult⟩ :=
            hStatements s (BC.Statement.rank_lt_blockRank_cons s tail) (Φ := Φ) hinj₀ hn₁ ha₁ himported
              (by simp only [hs, Finset.empty_subset]) rfl hp₁ hcons_c ht hty hf₀ hf₀_live hcs₁
              hs₁ hwρ hcons₁ hfrz_rt₁ hiso₁ hval₁ hi₁ hlayout hv₁ (hsaved.trans (hf₁.mono hL))
              hheadρ hΦ (((OutcomeCarry.of_prepared hk₁ hN₁ hR₁ hS₁ hL).1 hΦ hP3).2)
          have hresult₀ := hresult.of_checkingFamily saved hD ht.closed hinj₀ hρ.1 hC
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          by_cases hunit : out.isUnit
          · obtain ⟨Γ_rt_o, Eo, rfl⟩ := hunit
            obtain ⟨ρh, hρh, hisim, hframe⟩ := hresult₀
            obtain ⟨hi_o, Ξ_bc_o, μ, hcons_o, hfep_o, hfrz_o, hfrz_sub_o, hiso_o, hval_o, hμ,
              hag, o, hmem, hrel, hgood⟩ := hisim
            cases o with
            | state r Ξs Ωs =>
                obtain ⟨hr', hΞ, hΩ⟩ := hrel
                subst r
                subst Ξ_bc_o
                obtain ⟨hsig', hw', hp'⟩ := hgood .unit Ξs Ωs rfl
                have htail₀ := htail _ hmem Ξs Ωs rfl
                have hwρh := env_wellFormed_substSymbolicIds ρh hw'
                obtain ⟨Ctail, htailρ, hCtail⟩ :=
                  (renamedCheckingBodyMap ρh hD hρh.1).block hD htail₀ hbsy hsig' hw'
                    (Ωs.substSymbolicIds ρh) hwρh (.refl _)
                simp only [id_eq, hbfixed] at htailρ
                rw [← hbfixed ν₀] at htailρ
                have hcs_o : ∀ d ∈ Γ₀.constraints, BC.LftLe Γ_rt_o (some d.shorter) (some d.longer) := by
                  have hk_st := (Reorg.keepsFrozen hr₂).trans (EvalStmt.keepsFrozen hehead)
                  intro d hd
                  exact hk_st.2 d.shorter d.longer
                    (hfrz₁.symm ▸ hL (hf₀_live (Γ₀.liveValid d hd).1))
                    (hfrz₁.symm ▸ hL (hf₀_live (Γ₀.liveValid d hd).2))
                    (hcs₁ d hd)
                obtain ⟨out', hetail, htailResult⟩ :=
                  hBlocks tail (BC.Statement.blockRank_lt_blockRank_cons s tail) (Φ := Φ)
                    hinj₀ hμ hag himported
                    (by simp only [hbsy, Finset.empty_subset]) rfl hp' hcons_c ht hty hf₀ hf₀_live
                    hcs_o hsig' hwρh hcons_o hfrz_o hiso_o hval_o hi_o (hΩ.imp_right And.right)
                    hframe.2.1 ((hsaved.trans (hf₁.mono hL)).trans hframe.1) htailρ hΦ
                    (hframe.2.2.1 hΦ ((OutcomeCarry.of_prepared hk₁ hN₁ hR₁ hS₁ hL).1 hΦ hP3).2).2
                have hfinal := SourceResult.mono
                  (Out' := ⋃ (p) (hp : p ∈ Out_s), cont p hp)
                  (SourceResult.of_checkingFamily saved hD ht.closed hinj₀ hρh.1 hCtail htailResult)
                  (fun q hq => Set.mem_iUnion.mpr ⟨.state .unit Ξs Ωs,
                    Set.mem_iUnion.mpr ⟨hmem, hq⟩⟩)
                have hfixed := SourceResult.recheck himported hroot hfinal
                have hdiff_o : Γ₁_rt.frozen \ (liftContext Γ_bc Ξ₁ σ.applyLft).live ⊆
                    Γ_rt_o.frozen \ (liftContext Γ_bc Ξs σ.applyLft).live :=
                  frozen_sdiff_liftContext_subset_off ht hs₁ hfrz_rt₁ hfrz_o
                have hfep_all : BC.LftCtx.FrozenElimPreserved Ξ_bc Γ_rt
                    (liftContext Γ_bc Ξs σ.applyLft) Γ_rt_o :=
                  BC.LftCtx.ConservativeExt.frozenElimPreserved_trans hfep₁ hfep_o
                    (by rw [hfrz_bc₁]) hdiff₁
                refine ⟨out', .seqContinue ?_ (hr.trans hr₂) hehead hetail,
                  hfixed.prependOn hfep_all (by rw [← hfrz_bc₁]; exact hfrz_sub_o)
                    (hdiff₁.trans hdiff_o) ((hf₁.mono hL).trans hframe.1)
                    ((OutcomeCarry.of_prepared hk₁ hN₁ hR₁ hS₁ hL).trans hframe.2.2)⟩
                simp only [BC.Block.subst]
          · have hfinal := SourceResult.recheck himported hroot
              (SourceResult.sequence_exit hresult₀ hunit hexit)
            refine ⟨out, .seqExit (b_tail := BC.Block.subst σ tail) ?_ (hr.trans hr₂) hehead
              hunit,
              hfinal.prependOn hfep₁ (by rw [hfrz_bc₁]) hdiff₁ (hf₁.mono hL)
                (.of_prepared hk₁ hN₁ hR₁ hS₁ hL)⟩
            simp only [BC.Block.subst]

private theorem source_at_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStepProt D Δ Γ₀) (n : Nat) :
    SourceStatementLayoutAt D Δ Γ₀ n ∧ SourceBlockLayoutAt D Δ Γ₀ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hsyntax (k : Nat) :
          (∀ s : BC.Statement, BC.Statement.rank s = k → SourceStatementLayoutFor D Δ Γ₀ n s) ∧
          (∀ b : BC.Block, BC.Statement.blockRank b = k → SourceBlockLayoutFor D Δ Γ₀ n b) := by
        induction k using Nat.strong_induction_on with
        | h k ihsyntax =>
            constructor
            · intro s hs
              exact source_statement_step hD hcall ih s
                (fun b hb => (ihsyntax (BC.Statement.blockRank b) (hb.trans_eq hs)).2 b rfl)
            · intro b hb
              exact source_block_step hD b
                (fun s hs => (ihsyntax (BC.Statement.rank s) (hs.trans_eq hb)).1 s rfl)
                (fun tail ht =>
                  (ihsyntax (BC.Statement.blockRank tail) (ht.trans_eq hb)).2 tail rfl)
      exact ⟨fun s => (hsyntax (BC.Statement.rank s)).1 s rfl,
        fun b => (hsyntax (BC.Statement.blockRank b)).2 b rfl⟩

theorem source_statement_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallInductionStep D Δ Γ₀) (n : Nat) :
    SourceStatementAt D Δ Γ₀ n :=
  SourceStatementLayoutAt.exact (source_at_with_calls hD hcall.frozen n).1

theorem source_block_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallInductionStep D Δ Γ₀) (n : Nat) :
    SourceBlockAt D Δ Γ₀ n :=
  SourceBlockLayoutAt.exact (source_at_with_calls hD hcall.frozen n).2

theorem source_block_with_frozen_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStepProt D Δ Γ₀) (n : Nat) :
    SourceBlockAt D Δ Γ₀ n :=
  SourceBlockLayoutAt.exact (source_at_with_calls hD hcall n).2

end BorrowCheck.LLBCA.Call

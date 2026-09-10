module

public import BorrowCheck.LLBCA.Proofs.Sim.CyclicObservation

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Path.cycle_mem_append {π : Path} {e : PathElem} (he : e ≠ .cycle) :
    PathElem.cycle ∈ (π ++ [e]).projs ↔ PathElem.cycle ∈ π.projs := by
  change PathElem.cycle ∈ π.projs ++ [e] ↔ PathElem.cycle ∈ π.projs
  simp only [List.mem_append, List.mem_singleton, Ne.symm he, or_false]

private def Value.placeTransparentChild : Value → Option Value
  | .shrLoan _ _ _ v | .fakeMutLoan _ v | .virtualMutLoan _ _ v _ _ => some v
  | .deadMutBorrow _ _ _ v | .deadShrBorrow _ _ v | .bot v _ => v
  | _ => none

private theorem SharedSubtypeVT.adt_transparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v child : Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ v (.adt T αs τs))
    (hΓ : LftCtxWellFormed Γ) (hal : v.AllValidLifetimes Γ)
    (hc : v.placeTransparentChild = some child) :
    SharedSubtypeVT D Δ Γ child (.adt T αs τs) := by
  cases h with
  | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs =>
      subst hv
      simp only [Value.placeTransparentChild, Option.some.injEq] at hc
      subst child
      exact hs
  | virtualMutLoan hv hle hmem hs =>
      subst hv
      have hn : ¬ BC.LftDead Γ _ := UsableSharedLifetime.not_dead hΓ ⟨_, hal.1, hle⟩
      exact (hn hs.mutLoan_adt_inv.1).elim
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | cyclicMutLoan | fakeMutLoan
  | shrLoan | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [Value.placeTransparentChild, reduceCtorEq]

private theorem SharedSubtypeVT.cml_adt_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {T : String}
    {αs : List (Option Lifetime)} {τs' : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ (.cyclicMutLoan vis ℓ α τ_f τs) (.adt T αs τs')) :
    ∃ τ_view, τ_view ∈ τ_f :: τs ∧
      BC.SharedSubtype D Δ.toBC Γ τ_view (.adt T αs τs') := by
  cases h with
  | cyclicMutLoan hv hm hs =>
      cases hv
      exact ⟨_, hm, hs.mutLoan_adt_inv.2⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
  | mutLoan | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip
  | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | cons | bot
  | shrLoanLeft | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [reduceCtorEq]

private theorem PlaceEval.snapshot_shared_constructor_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hp : PlaceEval Γ Ω pre v P k out π) :
    ∀ {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
      {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Value} {vs : List Value},
      out = .adt T (some c) cons αs τs vs →
      P = [] → EnvRead Ω pre v → D.HasTypeDecl T T_d →
      SharedSubtypeVT D Δ Γ v (.adt T αs' τs') →
      ∃ tables : List (LoanId → BC.Value),
        Ω.SnapshotTables tables ∧
        SharedSubtypeVT D Δ Γ
          (v.cyclicSnapshots tables (if PathElem.cycle ∈ pre.projs then true else false))
          (.cons T c αs' τs' (T_d.fieldTypes c αs' τs')) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  induction hp with
  | base hP hout =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs
      subst_vars
      exact ⟨[], .nil rfl, hs.adt_constructor hT⟩
  | derefBox hv hP hp ih
  | derefMutBorrow hv hP hk hp ih
  | derefMutBorrowDerefCapa hv hP hk hle hp ih
  | fieldTuple hv hget hP hp ih
  | fieldAdt hv hget hP hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs
      rw [hn] at hP
      cases hP
  | derefShrBorrow hv hloan hP hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs
      cases hn
  | enterDeadMutBorrow hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs
      subst hv
      have hs' := hs.adt_transparent hΩ.lftWf (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.deadMutBorrow rfl rfl (.base rfl rfl))) hT hs'
      simp only [Path.cycle_mem_append (show PathElem.bot ≠ .cycle by decide)] at hobs
      refine ⟨tables, ht, ?_⟩
      rw [Value.cyclicSnapshots_deadMutBorrow]
      exact .deadMutBorrowSkip rfl hobs
  | enterDeadShrBorrow hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs
      subst hv
      have hs' := hs.adt_transparent hΩ.lftWf (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.deadShrBorrow rfl rfl (.base rfl rfl))) hT hs'
      simp only [Path.cycle_mem_append (show PathElem.bot ≠ .cycle by decide)] at hobs
      refine ⟨tables, ht, ?_⟩
      rw [Value.cyclicSnapshots_deadShrBorrow]
      exact .deadShrBorrowSkip rfl hobs
  | enterVirtualBottom hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs
      subst hv
      have hs' := hs.adt_transparent hΩ.lftWf (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.bot rfl rfl (.base rfl rfl))) hT hs'
      simp only [Path.cycle_mem_append (show PathElem.bot ≠ .cycle by decide)] at hobs
      refine ⟨tables, ht, ?_⟩
      rw [Value.cyclicSnapshots_bot]
      exact .botEnter rfl hobs
  | enterVirtualMutLoan hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs
      subst hv
      have hs' := hs.adt_transparent hΩ.lftWf (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl))) hT hs'
      simp only [Path.cycle_mem_append (show PathElem.loan ≠ .cycle by decide)] at hobs
      refine ⟨tables, ht, ?_⟩
      rw [Value.cyclicSnapshots_virtualMutLoan]
      exact .virtualMutLoanSkip rfl hobs
  | enterSharedLoan hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs
      subst hv
      have hs' := hs.adt_transparent hΩ.lftWf (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.shrLoan rfl rfl (.base rfl rfl))) hT hs'
      simp only [Path.cycle_mem_append (show PathElem.loan ≠ .cycle by decide)] at hobs
      refine ⟨tables, ht, ?_⟩
      rw [Value.cyclicSnapshots_shrLoan]
      exact .shrLoanLeft rfl hobs
  | enterFakeMutLoan hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs
      subst hv
      have hs' := hs.adt_transparent hΩ.lftWf (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))) hT hs'
      simp only [Path.cycle_mem_append (show PathElem.loan ≠ .cycle by decide)] at hobs
      refine ⟨tables, ht, ?_⟩
      rw [Value.cyclicSnapshots_fakeMutLoan]
      exact .fakeMutLoanSkip rfl hobs
  | @cyclicMutLoan pre borrowPath endPath source child out vis ℓ α β τ_p τ_c τ_f τs P k
      hv hborrow hp ih =>
      intro T T_d c cons αs αs' τs' τsTarget vs ho hn hr hT hs
      subst source
      obtain ⟨τ_view, hm, hview⟩ := hs.cml_adt_future
      have hchild := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hΩ.bindingsWf hchild
      have hbase := hΩ.toWellFormed.cml_payload_view hΩ.declsWf hr hborrow hm
      have hsource := BC.SharedSubtype.trans hΩ.declsWf hcw.toBC hbase hview
      subst P
      subst out
      obtain ⟨tables, ht, hobs, href, hi, ha, hbc⟩ :=
        hp.snapshot_constructor hinv hacyc hchild
          (List.mem_append_right _ (by simp)) hT hsource
      have hwf : Env.WellFormed D Δ Γ (Ω.cyclicSnapshots tables) := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive.toWellFormed
      obtain ⟨bases, htable⟩ := hwf.snapshot_table
      have hentry := htable (hborrow.cyclicSnapshots_cmb tables)
      obtain ⟨newBase, newSuffix, hshape⟩ :=
        Value.cyclicSnapshots_cml tables
          (if PathElem.cycle ∈ pre.projs then true else false) vis ℓ α τ_f τs
      refine ⟨tables ++ [bases], ht.snoc htable, ?_⟩
      rw [Value.cyclicSnapshots_snoc, hshape, Value.cyclicSnapshot]
      refine .cyclicMutLoan (β := none) rfl (List.mem_cons_self) ?_
      apply BC.SharedSubtype.mutLoanDeadLeft (α := none) rfl rfl (.empty)
      simpa only [hentry] using hobs

/-- Finite shared-view constructor preparation, including live-current cyclic
    loans. Only the retained-payload recursive call uses a BC-image premise;
    the starting value needs genuine SharedSubtypeVT support, not image
    equality. The original constructor index is fixed throughout. -/
theorem PlaceEval.snapshot_shared_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hp : PlaceEval Γ Ω pre v [] k (.adt T (some c) cons αs τs vs) π)
    (hr : EnvRead Ω pre v) (hT : D.HasTypeDecl T T_d)
    (hs : SharedSubtypeVT D Δ Γ v (.adt T αs' τs')) :
    ∃ tables : List (LoanId → BC.Value),
      Ω.SnapshotTables tables ∧
      SharedSubtypeVT D Δ Γ
        (v.cyclicSnapshots tables (if PathElem.cycle ∈ pre.projs then true else false))
        (.cons T c αs' τs' (T_d.fieldTypes c αs' τs')) ∧
      Refine D Δ Γ Ω (Ω.cyclicSnapshots tables) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshots tables) ∧
      (Ω.cyclicSnapshots tables).BorrowDepAcyclic ∧
      (Ω.cyclicSnapshots tables).toBC = Ω.toBC := by
  obtain ⟨tables, ht, hobs⟩ := hp.snapshot_shared_constructor_aux hinv hacyc rfl rfl hr hT hs
  obtain ⟨href, hi, ha, hbc⟩ := ht.refines hinv hacyc
  exact ⟨tables, ht, hobs, href, hi, ha, hbc⟩

end BorrowCheck.LLBCA

end

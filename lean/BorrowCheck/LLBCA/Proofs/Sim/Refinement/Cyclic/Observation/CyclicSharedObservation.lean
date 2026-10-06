module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicObservation

@[expose] public section

namespace BorrowCheck.LLBCA

private def Value.placeTransparentChild : Value → Option Value
  | .shrLoan _ _ _ v | .fakeMutLoan _ v | .virtualMutLoan _ _ v _ _ => some v
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => some v
  | .deadMutBorrow _ _ _ v | .deadShrBorrow _ _ v | .bot v _ => v
  | _ => none

private theorem SharedSubtypeVT.adt_transparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v child : Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ v (.adt T αs τs))
    (hal : v.AllValidLifetimes Γ)
    (hc : v.placeTransparentChild = some child) :
    SharedSubtypeVT D Δ Γ child (.adt T αs τs) := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [Value.placeTransparentChild, reduceCtorEq]
  | deadMutBorrowSkip hv hs | deadShrBorrowSkip hv hs | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs
  | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
      subst hv
      simp only [Value.placeTransparentChild, Option.some.injEq] at hc
      subst child
      exact hs
  | virtualMutLoan hv hle hmem hs =>
      subst hv
      have hn : ¬ BC.LftDead Γ _ := UsableSharedLifetime.not_dead ⟨_, hal.1, hle⟩
      exact (hn hs.mutLoan_adt_inv.1).elim
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | cyclicMutLoan | fakeMutLoan
  | shrLoan | box | botBot | adt | cons | bot | mutLoanRight | shrLoanRight
  | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [Value.placeTransparentChild, reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
  | activatedResBorrow | resLoanDeadRight | resBorrowDeadRight =>
      simp_all only [Value.placeTransparentChild, reduceCtorEq]

private theorem SharedSubtypeVT.cml_adt_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {T : String}
    {αs : List (Option Lifetime)} {τs' : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τs) (.adt T αs τs')) :
    ∃ τ_view, τ_view ∈ τ_f :: τs ∧
      BC.SharedSubtype D Δ.toBC Γ τ_view (.adt T αs τs') := by
  cases h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
  | cyclicMutLoan hv hm hs =>
      cases hv
      exact ⟨_, hm, hs.mutLoan_adt_inv.2⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | deadMutBorrow
  | deadMutBorrowSkip | shrBorrow | deadShrBorrow | deadShrBorrowSkip
  | mutLoan | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip
  | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | cons | bot
  | shrLoanLeft | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp_all only [reduceCtorEq]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
  | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
  | resLoanDeadRight | resBorrowDeadRight => simp_all only [reduceCtorEq]

private theorem SharedSubtypeVT.resLoan_not_adt
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value} {current : Value}
    {T : String} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hl : BC.LftLive Γ β₀)
    (h : SharedSubtypeVT D Δ Γ (.resLoan res ℓ α₀ α p current vis β₀ β f ts) (.adt T αs τs)) :
    False := by
  cases h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
  | resLoan hv ha hb hp hc hm hs =>
      cases hv
      exact SharedReservedRoot.resLoan (fun hd => (BC.LftDead.leDead hd hb).not_live hl) hs
  | var | lit | tuple | box | mutBorrow | deadMutBorrow | deadMutBorrowSkip | shrBorrow
  | deadShrBorrow | deadShrBorrowSkip | mutLoan | cyclicMutBorrow | cyclicMutLoan
  | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | botBot | botEnter | shrLoanLeft | adt | cons | resBorrow | cyclicResLoan | cyclicResBorrow
  | activatedResLoan | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
  | bot | mutLoanRight | shrLoanRight | mutBorrowDeadRight | shrBorrowDeadRight
  | resLoanDeadRight | resBorrowDeadRight => simp_all only [reduceCtorEq]

private theorem PlaceEval.snapshot_shared_constructor_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval Γ Ω pre v P k out π) :
    ∀ {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
      {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
      {τs τs' : List BC.Value} {vs : List Value},
      out = .adt T c cons αs τs vs →
      P = [] → EnvRead Ω pre v → D.HasTypeDecl T T_d →
      SharedSubtypeVT D Δ Γ v (.adt T αs' τs') →
      ∀ (hidden : Bool) (A : BC.LftSet),
      ∃ tables : List SnapTable,
        Ω.SnapshotTables D Δ Γ tables ∧
        SharedSubtypeVT D Δ Γ
          (v.cyclicSnapshots tables hidden A)
          (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  induction hp with
  | ifThenElse hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      subst hv
      cases hs with
      | var | lit | tuple | box | mutBorrow | deadMutBorrow | deadMutBorrowSkip | shrBorrow
      | deadShrBorrow | deadShrBorrowSkip | mutLoan | cyclicMutBorrow | cyclicMutLoan
      | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
      | botBot | botEnter | shrLoanLeft | adt | cons | resLoan | resBorrow | cyclicResLoan
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | activatedResLoanSkip
      | activatedResBorrowSkip | bot | mutLoanRight | shrLoanRight | mutBorrowDeadRight
      | shrBorrowDeadRight | resLoanDeadRight | resBorrowDeadRight | symbolicElim
      | symbolicSubtype | ifThenElseTrue | ifThenElseFalse => simp_all only [reduceCtorEq]
  | enterReservedLoan hv hk hp ih =>
      intro T Td c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      subst hv
      exact (hs.resLoan_not_adt (hΩ.allLive_of_envRead hr).2.2.1).elim
  | enterActivatedResLoan hv hp ih =>
      intro T Td c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      subst hv
      have hs' := hs.adt_transparent (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))) hT hs' hidden A
      refine ⟨tables, ht, ?_⟩
      obtain ⟨f', he⟩ := Value.cyclicSnapshots_activatedResLoan tables hidden A _ _ _ _ _ _
      rw [he]
      exact .activatedResLoanSkip rfl hobs
  | enterActivatedResBorrow hv hp ih =>
      intro T Td c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      subst hv
      have hs' := hs.adt_transparent (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hT hs' hidden A
      refine ⟨tables, ht, ?_⟩
      obtain ⟨p', he⟩ := Value.cyclicSnapshots_activatedResBorrow tables hidden A _ _ _ _ _
      rw [he]
      exact .activatedResBorrowSkip rfl hobs
  | cyclicResBorrow hv hP hk hl hp ih =>
      intro T Td c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      rw [hn] at hP
      cases hP
  | base hP hout =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      subst_vars
      exact ⟨[], .nil rfl, hs.adt_constructor hT⟩
  | derefBox hv hP hp ih
  | derefMutBorrow hv hP hk hp ih
  | derefMutBorrowDerefCapa hv hP hk hle hp ih
  | fieldTuple hv hget hP hp ih
  | fieldAdt hv hget hP hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      rw [hn] at hP
      cases hP
  | derefShrBorrow hv hloan hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      cases hn
  | enterDeadMutBorrow hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      subst hv
      have hs' := hs.adt_transparent (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.deadMutBorrow rfl rfl (.base rfl rfl))) hT hs' hidden _
      refine ⟨tables, ht, ?_⟩
      rw [Value.cyclicSnapshots_deadMutBorrow]
      exact .deadMutBorrowSkip rfl hobs
  | enterDeadShrBorrow hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      subst hv
      have hs' := hs.adt_transparent (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.deadShrBorrow rfl rfl (.base rfl rfl))) hT hs' hidden _
      refine ⟨tables, ht, ?_⟩
      rw [Value.cyclicSnapshots_deadShrBorrow]
      exact .deadShrBorrowSkip rfl hobs
  | enterVirtualBottom hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      subst hv
      have hs' := hs.adt_transparent (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.bot rfl rfl (.base rfl rfl))) hT hs' hidden _
      refine ⟨tables, ht, ?_⟩
      rw [Value.cyclicSnapshots_bot]
      exact .botEnter rfl hobs
  | enterVirtualMutLoan hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      subst hv
      have hs' := hs.adt_transparent (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl))) hT hs' hidden _
      refine ⟨tables, ht, ?_⟩
      rw [Value.cyclicSnapshots_virtualMutLoan]
      exact .virtualMutLoanSkip rfl hobs
  | enterSharedLoan hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      subst hv
      have hs' := hs.adt_transparent (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.shrLoan rfl rfl (.base rfl rfl))) hT hs' hidden _
      refine ⟨tables, ht, ?_⟩
      rw [Value.cyclicSnapshots_shrLoan]
      exact .shrLoanLeft rfl hobs
  | enterFakeMutLoan hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hT hs hidden A
      subst hv
      have hs' := hs.adt_transparent (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))) hT hs' hidden _
      refine ⟨tables, ht, ?_⟩
      rw [Value.cyclicSnapshots_fakeMutLoan]
      exact .fakeMutLoanSkip rfl hobs
  | @cyclicMutLoan pre borrowPath endPath source child out vis ℓ Α_c α β τ_p τ_c τ_f τs P k
      hv hborrow hp ih =>
      intro T T_d c cons αs αs' τs' τsTarget vs ho hn hr hT hs hidden A
      subst source
      obtain ⟨τ_view, hm, hview⟩ := hs.cml_adt_future
      have hchild := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hΩ.bindingsWf hchild
      have hbase := hΩ.toWellFormed.cml_payload_view hΩ.declsWf hr hborrow hm
      have hsource := BC.SharedSubtype.trans hΩ.declsWf hcw.toBC hbase hview
      subst P
      subst out
      obtain ⟨tables, ht, hobs, href, hi, hbc⟩ :=
        hp.snapshot_constructor hinv hchild
          (List.mem_append_right _ (by simp)) hT hsource
      have hwf : Env.WellFormed D Δ Γ (Ω.cyclicSnapshots tables) := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive.toWellFormed
      obtain ⟨bases, htable⟩ := hwf.snapshot_table
      have hentry := htable (hborrow.cyclicSnapshots_cmb tables)
      obtain ⟨newBase, newSuffix, hshape⟩ :=
        Value.cyclicSnapshots_cml tables hidden vis A ℓ α τ_f τs
      refine ⟨tables ++ [bases], ht.snoc htable, ?_⟩
      rw [Value.cyclicSnapshots_snoc, hshape, Value.cyclicSnapshot]
      refine .cyclicMutLoan (β := none) rfl (List.mem_cons_self) ?_
      apply BC.SharedSubtype.mutLoanDeadLeft (α := none) rfl rfl (.empty)
      rw [Env.alphaAt_append (Q := [PathElem.cycle]) hborrow] at hobs
      simpa only [hentry, Value.alphaAt] using hobs

/-- Finite shared-view constructor preparation, including live-current cyclic
    loans. Only the retained-payload recursive call uses a BC-image premise;
    the starting value needs genuine SharedSubtypeVT support, not image
    equality. The original constructor index is fixed throughout. -/
theorem PlaceEval.snapshot_shared_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval Γ Ω pre v [] k (.adt T c cons αs τs vs) π)
    (hr : EnvRead Ω pre v) (hT : D.HasTypeDecl T T_d)
    (hs : SharedSubtypeVT D Δ Γ v (.adt T αs' τs')) :
    ∃ tables : List SnapTable,
      Ω.SnapshotTables D Δ Γ tables ∧
      SharedSubtypeVT D Δ Γ
        (v.cyclicSnapshots tables (Ω.snapshotPathMode pre) (Ω.alphaAt Γ pre))
        (.cons T c τs' (T_d.fieldTypes c αs' τs')) ∧
      Refine D Δ Γ Ω (Ω.cyclicSnapshots tables) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshots tables) ∧
      (Ω.cyclicSnapshots tables).toBC = Ω.toBC := by
  obtain ⟨tables, ht, hobs⟩ := hp.snapshot_shared_constructor_aux hinv rfl rfl hr hT hs
    (Ω.snapshotPathMode pre) (Ω.alphaAt Γ pre)
  obtain ⟨href, hi, hbc⟩ := ht.refines hinv
  exact ⟨tables, ht, hobs, href, hi, hbc⟩

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicObservation
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

private def Value.placeTransparentChild : Value → Option Value
  | .shrLoan _ _ _ v | .fakeMutLoan _ v | .virtualMutLoan _ _ v _ _ => some v
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => some v
  | .deadMutBorrow _ _ _ _ _ v | .deadShrBorrow _ _ _ v | .bot v _ => v
  | _ => none

private theorem SharedSubtypeVT.adt_transparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v child : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty}
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (h : SharedSubtypeVT D Δ Γ v τ_p)
    (hal : v.AllValidLifetimes Γ)
    (hc : v.placeTransparentChild = some child) :
    SharedSubtypeVT D Δ Γ child τ_p := by
  cases h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [BC.Ty.MatchTarget, reduceCtorEq, false_and, exists_false, or_self]
  | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs
  | deadShrBorrowEnter hv hs | deadMutBorrowEnter hv hs
  | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs =>
      subst hv
      simp only [Value.placeTransparentChild, Option.some.injEq] at hc
      subst child
      exact hs
  | virtualMutLoan hv hle hmem hs =>
      subst hv
      have hn : ¬ BC.LftDead Γ _ := not_dead_of_live_le hal.1 hle
      exact (hn (htgt.mutLoan_inv hs).1).elim
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | folded | deadMutBorrow
  | shrBorrow | deadShrBorrow | mutLoan | cyclicMutLoan | fakeMutLoan
  | shrLoan | box | botBot | adt | variants | consVariants | variantsAdt | variantsCons | cons | bot
  | mutLoanRight | shrLoanRight | fnPtr
  | shrBorrowDeadRight | mutBorrowDeadRight =>
      simp_all only [Value.placeTransparentChild, BC.Ty.MatchTarget, reduceCtorEq, false_and,
        exists_false, or_self]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
  | activatedResBorrow | resLoanDeadRight | resBorrowRight =>
      simp_all only [Value.placeTransparentChild, BC.Ty.MatchTarget, reduceCtorEq, false_and,
        exists_false, or_self]

private theorem SharedSubtypeVT.cml_adt_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {τ_p τ_n : BC.Ty} (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (h : SharedSubtypeVT D Δ Γ (.cyclicMutLoan vis ℓ Α_c α τ_f τs) τ_p) :
    ∃ τ_view, τ_view ∈ τ_f :: τs ∧
      BC.SharedSubtype D Δ.toBC Γ τ_view τ_p := by
  cases h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
  | cyclicMutLoan hv hm hs =>
      cases hv
      exact ⟨_, hm, (htgt.mutLoan_inv hs).2⟩
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | folded | deadMutBorrow
  | shrBorrow | deadShrBorrow
  | mutLoan | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip
  | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | variants | consVariants
  | variantsAdt | variantsCons | cons | bot
  | shrLoanLeft | mutLoanRight | shrLoanRight | fnPtr
  | deadShrBorrowEnter | deadMutBorrowEnter | shrBorrowDeadRight | mutBorrowDeadRight =>
      simp_all only [BC.Ty.MatchTarget, reduceCtorEq, false_and, exists_false, or_self]
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan
  | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
  | resLoanDeadRight | resBorrowRight =>
      simp_all only [BC.Ty.MatchTarget, reduceCtorEq, false_and, exists_false, or_self]

private theorem SharedSubtypeVT.resLoan_not_adt
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {current : Value}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty}
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n) (hl : BC.LftLive Γ β₀)
    (h : SharedSubtypeVT D Δ Γ (.resLoan res ℓ α₀ α p current vis β₀ β f ts) τ_p) :
    False := by
  cases h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
  | resLoan hv ha hb hp hc hm hs =>
      cases hv
      exact htgt.not_reservedRoot
        (SharedReservedRoot.resLoan (fun hd => (BC.LftDead.leDead hd hb).not_live hl) hs)
  | var | lit | tuple | box | mutBorrow | deadMutBorrow | shrBorrow
  | deadShrBorrow | mutLoan | cyclicMutBorrow | pinnedMutBorrow | folded | cyclicMutLoan
  | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | botBot | botEnter | shrLoanLeft | adt | variants | consVariants | variantsAdt | variantsCons
  | cons | resBorrow | cyclicResLoan | cyclicResBorrow
  | activatedResLoan | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
  | bot | mutLoanRight | shrLoanRight
  | deadShrBorrowEnter | deadMutBorrowEnter | shrBorrowDeadRight | mutBorrowDeadRight
  | resLoanDeadRight | resBorrowRight | fnPtr =>
      simp_all only [BC.Ty.MatchTarget, reduceCtorEq, false_and, exists_false, or_self]

private theorem PlaceEval.snapshot_shared_constructor_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v P k out π) :
    ∀ {T : String} {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty},
      out.ConsLeaf T c →
      P = [] → EnvRead Ω pre v → D.HasTypeDecl T T_d → BC.Ty.MatchTarget T T_d c τ_p τ_n →
      SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ_p →
      ∃ (tables : List SnapTable) (w : Value),
        Ω.SnapshotTables D Δ Γ tables ∧ EnvRead (Ω.cyclicSnapshots tables) pre w ∧
        SharedSubtypeVT D Δ (Env.hctx Γ Ω) w τ_n := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  induction hp with
  | ifThenElse hv hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hT htgt hs
      subst hv
      cases hs with
      | var | lit | tuple | box | mutBorrow | deadMutBorrow | shrBorrow
      | deadShrBorrow | mutLoan | cyclicMutBorrow | pinnedMutBorrow | folded | cyclicMutLoan
      | virtualMutLoan | fakeMutLoan | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
      | botBot | botEnter | shrLoanLeft | adt | variants | consVariants | variantsAdt | variantsCons
      | cons | resLoan | resBorrow | cyclicResLoan
      | cyclicResBorrow | activatedResLoan | activatedResBorrow | activatedResLoanSkip
      | activatedResBorrowSkip | bot | mutLoanRight | shrLoanRight
      | resLoanDeadRight | resBorrowRight | symbolicElim
      | deadShrBorrowEnter | deadMutBorrowEnter | shrBorrowDeadRight | mutBorrowDeadRight
      | symbolicSubtype | ifThenElseTrue | ifThenElseFalse | fnPtr =>
        simp_all only [BC.Ty.MatchTarget, reduceCtorEq, false_and, exists_false, or_self]
  | enterReservedLoan hv hk hp ih =>
      intro T Td c τ_p τ_n ho hn hr hT htgt hs
      subst hv
      exact (hs.resLoan_not_adt htgt (hΩ.allLive_read_hctx hr).2.2.1).elim
  | enterActivatedResLoan hv hp ih =>
      intro T Td c τ_p τ_n ho hn hr hT htgt hs
      subst hv
      have hs' := hs.adt_transparent htgt (hΩ.allLive_read_hctx hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.activatedResLoan rfl rfl (.base rfl rfl))) hT htgt hs'
      obtain ⟨f₁, c₁, hroot⟩ := hr.cyclicSnapshots_activatedResLoan tables
      have hc := (hroot.append (Read.activatedResLoan rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .activatedResLoanSkip rfl hobs⟩
  | enterActivatedResBorrow hv hp ih =>
      intro T Td c τ_p τ_n ho hn hr hT htgt hs
      subst hv
      have hs' := hs.adt_transparent htgt (hΩ.allLive_read_hctx hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.activatedResBorrow rfl rfl (.base rfl rfl))) hT htgt hs'
      obtain ⟨p₁, c₁, hroot⟩ := hr.cyclicSnapshots_activatedResBorrow tables
      have hc := (hroot.append (Read.activatedResBorrow rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .activatedResBorrowSkip rfl hobs⟩
  | cyclicResBorrow hv hP hk hl hp ih =>
      intro T Td c τ_p τ_n ho hn hr hT htgt hs
      rw [hn] at hP
      cases hP
  | base hP hout =>
      intro T T_d c τ_p τ_n ho hn hr hT htgt hs
      subst_vars
      have hw := Env.wellFormed_read_at hΩ.bindingsWf hr hΩ.declsWf
      exact ⟨[], _, .nil rfl, hr, hs.leaf_target hT htgt ho hΩ.declsWf hw⟩
  | derefBox hv hP hp ih
  | derefMutBorrow hv hP hk hp ih
  | derefMutBorrowDerefCapa hv hP hk hle hp ih
  | derefPinnedMutBorrow hv hP hk hp ih
  | fieldTuple hv hget hP hp ih
  | fieldAdt hv hget hP hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hT htgt hs
      rw [hn] at hP
      cases hP
  | fieldVariants hv hget hP hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hT htgt hs
      rw [hn] at hP
      cases hP
  | derefShrBorrow hv hloan hk hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hT htgt hs
      cases hn
  | enterVirtualBottom hv hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hT htgt hs
      subst hv
      have hs' := hs.adt_transparent htgt (hΩ.allLive_read_hctx hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.bot rfl rfl (.base rfl rfl))) hT htgt hs'
      obtain ⟨c₁, hroot⟩ := hr.cyclicSnapshots_bot tables
      have hc := (hroot.append (Read.bot rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .botEnter rfl hobs⟩
  | enterDeadMutBorrow hv hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hT htgt hs
      subst hv
      have hs' := hs.adt_transparent htgt (hΩ.allLive_read_hctx hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.deadMutBorrow rfl rfl (.base rfl rfl))) hT htgt hs'
      obtain ⟨c₁, hroot⟩ := hr.cyclicSnapshots_deadMutBorrow tables
      have hc := (hroot.append (Read.deadMutBorrow rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .deadMutBorrowEnter rfl hobs⟩
  | enterDeadShrBorrow hv hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hT htgt hs
      subst hv
      have hs' := hs.adt_transparent htgt (hΩ.allLive_read_hctx hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.deadShrBorrow rfl rfl (.base rfl rfl))) hT htgt hs'
      obtain ⟨c₁, hroot⟩ := hr.cyclicSnapshots_deadShrBorrow tables
      have hc := (hroot.append (Read.deadShrBorrow rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .deadShrBorrowEnter rfl hobs⟩
  | enterVirtualMutLoan hv hk hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hT htgt hs
      subst hv
      have hs' := hs.adt_transparent htgt (hΩ.allLive_read_hctx hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl))) hT htgt hs'
      obtain ⟨c₁, τs₁, hroot⟩ := hr.cyclicSnapshots_virtualMutLoan tables
      have hc := (hroot.append (Read.virtualMutLoan rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .virtualMutLoanSkip rfl hobs⟩
  | enterSharedLoan hv hk hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hT htgt hs
      subst hv
      have hs' := hs.adt_transparent htgt (hΩ.allLive_read_hctx hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.shrLoan rfl rfl (.base rfl rfl))) hT htgt hs'
      obtain ⟨vis₁, c₁, hroot, -⟩ := hr.cyclicSnapshots_shrLoan tables
      have hc := (hroot.append (Read.shrLoan rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .shrLoanLeft rfl hobs⟩
  | enterFakeMutLoan hv hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hT htgt hs
      subst hv
      have hs' := hs.adt_transparent htgt (hΩ.allLive_read_hctx hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))) hT htgt hs'
      obtain ⟨c₁, hroot⟩ := hr.cyclicSnapshots_fakeMutLoan tables
      have hc := (hroot.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .fakeMutLoanSkip rfl hobs⟩
  | @cyclicMutLoan pre borrowPath endPath source child out vis ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ_f τs
      P k hv hborrow hp ih =>
      intro T T_d c τ_p τ_n ho hn hr hT htgt hs
      subst source
      obtain ⟨τ_view, hm, hview⟩ := hs.cml_adt_future htgt
      have hchild := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hΩ.bindingsWf hchild hΩ.declsWf
      have hbase := hΩ.toWellFormed.cml_payload_viewH hr hborrow hm
      have hsource := BC.SubtypeM.trans hbase hview
      subst P
      obtain ⟨tables, w, ht, hw, hobs, href, hi, hbc⟩ :=
        hp.snapshot_constructor hinv ho hchild
          (List.mem_append_right _ (by simp)) hT htgt hsource
      have hwf : Env.WellFormed D Δ Γ (Ω.cyclicSnapshots tables) := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive.toWellFormed
      obtain ⟨bases, htable⟩ := hwf.snapshot_table
        (by simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive.allLive)
      have hborrowk := hborrow.cyclicSnapshots_cmb tables
      have hentry := htable hborrowk
      have hc := (hborrowk.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))).det hw
      obtain ⟨σ, σs, hrootk⟩ := hr.cyclicSnapshots_cml tables
      obtain ⟨xs, hroot, -⟩ := hrootk.cyclicSnapshot_cml_shared bases
      rw [← Env.cyclicSnapshots_snoc] at hroot
      refine ⟨tables ++ [bases], _, ht.snoc htable, hroot, ?_⟩
      refine .cyclicMutLoan (β := none) rfl (List.mem_cons_self) ?_
      apply BC.SubtypeM.mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (.emptyDead rfl)
      rw [hentry, hc]
      exact hobs

/-- Finite shared-view constructor preparation, including live-current cyclic
    loans. Only the retained-payload recursive call uses a BC-image premise;
    the starting value needs genuine SharedSubtypeVT support, not image
    equality. The original constructor index is fixed throughout; at a folded ADT target it
    has no existential lifetimes. Place evaluation and the shared views run in `Γ ∪ {hidden(Ω), ∅}`. -/
theorem PlaceEval.snapshot_shared_constructor_target
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {τ_p τ_n : BC.Ty} {out : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v [] k out π) (hleaf : out.ConsLeaf T c)
    (hr : EnvRead Ω pre v) (hT : D.HasTypeDecl T T_d)
    (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (hs : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ_p) :
    ∃ (tables : List SnapTable) (w : Value),
      Ω.SnapshotTables D Δ Γ tables ∧ EnvRead (Ω.cyclicSnapshots tables) pre w ∧
      SharedSubtypeVT D Δ (Env.hctx Γ Ω) w τ_n ∧
      Refine D Δ Γ Ω (Ω.cyclicSnapshots tables) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshots tables) ∧
      (Ω.cyclicSnapshots tables).toBC = Ω.toBC := by
  obtain ⟨tables, w, ht, hw, hobs⟩ :=
    hp.snapshot_shared_constructor_aux hinv hleaf rfl hr hT htgt hs
  obtain ⟨href, hi, hbc⟩ := ht.refines hinv
  exact ⟨tables, w, ht, hw, hobs, href, hi, hbc⟩

/-- `PlaceEval.snapshot_shared_constructor_target` at a folded ADT. -/
theorem PlaceEval.snapshot_shared_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {αs' : List (Option Lifetime)}
    {τs' : List BC.Ty} {out : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v [] k out π) (hleaf : out.ConsLeaf T c)
    (hr : EnvRead Ω pre v) (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hs : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    ∃ (tables : List SnapTable) (w : Value),
      Ω.SnapshotTables D Δ Γ tables ∧ EnvRead (Ω.cyclicSnapshots tables) pre w ∧
      SharedSubtypeVT D Δ (Env.hctx Γ Ω) w
        (.cons T c τs' (T_d.fieldTypes c αs' τs')) ∧
      Refine D Δ Γ Ω (Ω.cyclicSnapshots tables) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshots tables) ∧
      (Ω.cyclicSnapshots tables).toBC = Ω.toBC :=
  hp.snapshot_shared_constructor_target hinv hleaf hr hT (Or.inl ⟨αs', τs', rfl, rfl, hex⟩) hs

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotSeries
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorInitial
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess

@[expose] public section

namespace BorrowCheck.LLBCA

theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_adt_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.adt T αs τs)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.adt T αs τs) := by
  exact ⟨h.mutLoan_adt_dead, .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_adt_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.adt T αs τs)) :
    BC.SharedSubtype D Δ Γ σ (.adt T αs τs) :=
  .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

private theorem _root_.BorrowCheck.BC.SharedSubtype.not_adt_mutBorrow
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {σ_p σ_c : BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutBorrow α σ_p σ_c) (.adt T αs τs)) : False := by
  have he := h.toShape
  simp only [BC.Value.shape, reduceCtorEq] at he

private theorem _root_.BorrowCheck.BC.SharedSubtype.not_adt_shrBorrow
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option BC.LftVar} {σ : BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrBorrow α σ) (.adt T αs τs)) : False := by
  have he := h.toShape
  simp only [BC.Value.shape, reduceCtorEq] at he

private theorem _root_.BorrowCheck.BC.SharedSubtype.not_adt_bot
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {σ : BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.bot σ) (.adt T αs τs)) : False := by
  exact h.not_bot_adt

/-- `BC.SharedSubtype.mutLoan_adt_inv` under `⊢_G ≤ˢ`. -/
theorem SharedSubtypeMixed.mutLoan_adt_inv
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    {α : Option Lifetime} {σ : BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value} {ε : Polarity}
    (h : SharedSubtypeMixed D Δ Γ G ε (.mutLoan α σ) (.adt T αs τs)) :
    BC.LftDead Γ α ∧ SharedSubtypeMixed D Δ Γ G ε σ (.adt T αs τs) :=
  ⟨h.pkill.mutLoan_adt_dead, .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

private theorem SharedSubtypeMixed.shrLoan_adt_inv
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {α : Option Lifetime} {σ : BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.shrLoan α σ) (.adt T αs τs)) :
    SharedSubtypeMixed D Δ Γ G ε σ (.adt T αs τs) :=
  .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

/-- The ordinary-decreasing pass exposes an actual constructor without
    guessing field types or identifying shared views with actual conversion. -/
theorem Value.cyclicSnapshot_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hw : (Value.adt T c cons αs τs vs).WellFormed D Δ Γ Α allow)
    (hb : (Value.adt T c cons αs τs vs).SnapshotBounds D Δ Γ Α bases)
    (hs : SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      (Value.adt T c cons αs τs vs).toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ)
      ((Value.adt T c cons αs τs vs).cyclicSnapshot bases true Α).toBC
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  have hw' := Value.cyclicSnapshot_wellFormed _ true hD hw.to_allowDead hb (fun _ => rfl)
  have hr := Value.cyclicSnapshot_repr _ true hD hw hb
  have hd := hr.toBC_sharedSubtype hD hw hw'
  have hfold := SharedSubtypeMixed.transRule hd hs
  simp only [Value.cyclicSnapshot, Bool.or_true, Value.toBC] at hfold ⊢
  exact hfold.constructor_target hD hT (by
    simpa only [Value.cyclicSnapshot, Bool.or_true, Value.toBC] using hw'.toBC) (by
    simpa only [Value.cyclicSnapshot, Bool.or_true, Value.toBC] using (hw'.weak hD).toBC_closed)

/-- Source retained typing and the actual indexed future chain recover every
    selected future as a shared bound on the retained BC image. -/
theorem Env.WellFormed.cml_payload_view
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env} {allow : Bool}
    {π π_b : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f τ_view : BC.Value} {τs : List BC.Value} {v : Value}
    (hΩ : Env.WellFormed D Δ Γ Ω allow) (hD : D.WellFormed)
    (hl : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v))
    (hm : τ_view ∈ τ_f :: τs) :
    SharedSubtypeGhostPol D Δ Γ (.pm Γ) v.toBC τ_view := by
  obtain ⟨Α, hlw⟩ := hΩ.wellFormed_read hl
  obtain ⟨π_b', β', τ_p'_0, τ_p', τ_c'_0, τ_c', v', hb', ht⟩ := hΩ.cmlToCmb hl
  have hπ := hΩ.cmbUnique hb hb'
  subst π_b'
  have heq := hb.det hb'
  cases heq
  obtain ⟨Α_c, hcw⟩ := hΩ.wellFormed_read
    (hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  exact SharedSubtypeMixed.transRule
    (SubtypeMixed.toSharedRecPol hD ht hcw.toBC)
    ((hlw.2.2.1.mem_subtypePm hm).toSharedRecPol hD hlw.2.2.2.1.toL)

private theorem PlaceEval.snapshot_constructor_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval Γ Ω pre v P k out π) :
    ∀ {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
      {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
      {τs τs' : List BC.Value} {vs : List Value},
      out = .adt T c cons αs τs vs →
      P = [] →
      EnvRead Ω pre v → PathElem.cycle ∈ pre.projs →
      D.HasTypeDecl T T_d →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ) v.toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs') →
      ∃ (tables : List SnapTable) (w : Value),
        Ω.SnapshotTables D Δ Γ tables ∧ EnvRead (Ω.cyclicSnapshots tables) pre w ∧
        SharedSubtypeGhostPol D Δ Γ (.pm Γ) w.toBC (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  induction hp with
  | ifThenElse hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst hv
      have hh' := sharedAdtHead_backM hs (by simp only [sharedAdtHead])
      simp only [Value.toBC] at hh'
      split at hh'
      · simp only [sharedAdtHead, Bool.false_eq_true] at hh'
      · simp only [sharedAdtHead, Bool.false_eq_true] at hh'
  | @enterReservedLoan pre endPath source child out res vis ℓ α₀ β₀ α β p f ts P k
      hv hcap hp ih =>
      intro T Td c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst source
      obtain ⟨Α, hw⟩ := hΩ.wellFormed_of_envRead hr
      obtain ⟨β, rfl, hβ⟩ := LftLe.live_right_coe hw.2.1 β₀ rfl (hΩ.allLive_of_envRead hr).2.2.1
      cases res with
      | false =>
          cases vis with
          | false =>
              exact ((hw.2.2.2.2.2.2.2.2.1 rfl).not_live hβ).elim
          | true =>
              simp only [Value.toBC] at hs
              exact (hs.pkill.mutLoan_adt_dead.not_live hβ).elim
      | true =>
          simp only [Value.toBC] at hs
          have hfalse : False := SharedReservedRoot.resLoan (fun hd => hd.not_live hβ) hs.pkill
          exact hfalse.elim
  | enterActivatedResBorrow hv hp ih =>
      intro T Td c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst hv
      have hshape := hs.pkill.toShape
      simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
  | cyclicResBorrow hv hP hcap hloan hp ih =>
      intro T Td c cons αs αs' τs τs' vs ho hn hr hh hT hs
      rw [hn] at hP
      cases hP
  | @enterActivatedResLoan pre endPath source child out α β p current f P k hv hp ih =>
      intro T Td c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst source
      have hwr := Env.wellFormed_read_at hΩ.bindingsWf hr
      have hvr := hΩ.allLive_of_envRead hr
      simp only [Value.toBC] at hs
      cases β with
      | some β =>
          have hfalse : False :=
            SharedReservedRoot.resLoan (fun hd => hd.not_live hvr.2.1) hs.pkill
          exact hfalse.elim
      | none =>
          have hhead := BC.Value.WellFormedL.resLoan_iff.mp hwr.2.1.toL
          have hchildType := hwr.2.2.2.toSharedRecPol hΩ.declsWf hwr.2.2.1.toBC
          have hchildView : SharedSubtypeGhostPol D Δ Γ (.pm Γ) child.toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
            .transRule hchildType (.transRule
              (.resLoanDeadRight rfl rfl hwr.1 hhead.1 (hhead.1.symm.trans hhead.2.1)) hs)
          have hchildRead := hr.append (.activatedResLoan rfl rfl (.base rfl rfl))
          have hhchild : PathElem.cycle ∈ (pre ++ [PathElem.loan]).projs :=
            List.mem_append_left _ hh
          obtain ⟨tables, w, ht, hwread, hobs⟩ := ih ho hn hchildRead hhchild hT hchildView
          obtain ⟨href, hi, hbc⟩ := ht.refines hinv
          have hwf : Env.WellFormedAndLive D Δ Γ (Ω.cyclicSnapshots tables) := by
            simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
          obtain ⟨bases, htable⟩ := hwf.toWellFormed.snapshot_table hwf.allLive
          obtain ⟨f₁, u, hroot⟩ := hr.cyclicSnapshots_activatedResLoan tables
          have hu := (hroot.append (Read.activatedResLoan rfl rfl (.base rfl rfl))).det hwread
          subst hu
          have hpost := Env.wellFormed_read_at hwf.bindingsWf hwread
          have hbounds := hwf.toWellFormed.snapshot_bounds_read htable hwread
            (hwf.allLive_of_envRead hwread) hwf.allLive
          have hidx : (Ω.cyclicSnapshots tables).alphaAt Γ (pre ++ [PathElem.loan]) =
              (Ω.cyclicSnapshots tables).alphaAt Γ pre := by
            rw [Env.alphaAt_append hroot]
            rfl
          rw [hidx] at hpost hbounds
          have hnew := Value.cyclicSnapshot_wellFormed u true hΩ.declsWf hpost.to_allowDead
            hbounds (fun _ => rfl)
          have hrepr := Value.cyclicSnapshot_repr u true hΩ.declsWf hpost hbounds
          have hdec := hrepr.toBC_sharedSubtype hΩ.declsWf hpost hnew
          have hobs' := SharedSubtypeMixed.transRule hdec hobs
          obtain ⟨r, hrr, hstar⟩ := hroot.cyclicSnapshot bases
          rw [hroot.snapshotPathMode_of_cycle hh, htable.ctx, htable.decls] at hstar
          simp only [Value.cyclicSnapshot, Option.isNone, Bool.true_and, ↓reduceIte] at hstar
          obtain ⟨f', rfl, hf'⟩ := Value.RealizedStar.inv_activatedResLoan hstar
          have ht' := ht.snoc htable
          obtain ⟨href', hi', hbc'⟩ := ht'.refines hinv
          have hwf' : Env.WellFormedAndLive D Δ Γ (Ω.cyclicSnapshots (tables ++ [bases])) := by
            simpa only [Env.consAnonList_nil] using hi'.core.wellFormedAndLive
          rw [← Env.cyclicSnapshots_snoc] at hrr
          have hnewRoot := Env.wellFormed_read_at hwf'.bindingsWf hrr
          refine ⟨tables ++ [bases], _, ht', hrr, ?_⟩
          have hnewHead := BC.Value.WellFormedL.resLoan_iff.mp hnewRoot.2.1.toL
          simp only [Value.toBC]
          apply SharedSubtypeMixed.transRule (.resLoanActivate rfl rfl hnewRoot.1 hnewHead.1
            (hnewHead.1.symm.trans hnewHead.2.1))
          apply SharedSubtypeMixed.mutLoanDeadLeft rfl rfl .empty
          exact .transRule (.of_bc_pm (hf' _ _))
            (.transRule (.of_bc_pm ((htable.erase _ _ _).shared (Δ := Δ.toBC) Γ)) hobs')
  | base hP hout =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst_vars
      obtain ⟨bases, htable⟩ := hΩ.toWellFormed.snapshot_table hΩ.allLive
      have hw := Env.wellFormed_read_at hΩ.bindingsWf hr
      have hb := hΩ.toWellFormed.snapshot_bounds_read htable hr (hΩ.allLive_of_envRead hr)
        hΩ.allLive
      have hsnap := Value.cyclicSnapshot_constructor hΩ.declsWf hT hw hb hs
      obtain ⟨r, hrr, hstar⟩ := hr.cyclicSnapshot bases
      rw [hr.snapshotPathMode_of_cycle hh, htable.ctx, htable.decls] at hstar
      exact ⟨[bases], r, .cons rfl htable (.nil rfl), hrr,
        .transRule (.of_bc_pm (Value.RealizedStar.toBC_shared hstar _ _)) hsnap⟩
  | derefBox hv hP hp ih
  | derefMutBorrow hv hP hk hp ih
  | derefMutBorrowDerefCapa hv hP hk hle hp ih
  | fieldTuple hv hget hP hp ih
  | fieldAdt hv hget hP hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      rw [hn] at hP
      cases hP
  | derefShrBorrow hv hloan hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      cases hn
  | enterVirtualBottom hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst hv
      simp only [Value.toBC] at hs
      exact hs.pkill.not_bot_adt.elim
  | enterVirtualMutLoan hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst hv
      simp only [Value.toBC] at hs
      have hd := (SharedSubtypeMixed.mutLoan_adt_inv (α := some _) hs).1
      exact (hd.not_live (hΩ.allLive_of_envRead hr).2.1).elim
  | @enterSharedLoan pre endPath source child out vis ℓ α P k hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst source
      have hrchild := hr.append (Read.shrLoan rfl rfl (.base rfl rfl))
      have hhchild : PathElem.cycle ∈ (pre ++ [PathElem.loan]).projs :=
        List.mem_append_left _ hh
      cases vis with
      | false =>
          simp only [Value.toBC] at hs
          obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn hrchild hhchild hT hs
          obtain ⟨vis', c', hroot, hvis⟩ := hr.cyclicSnapshots_shrLoan tables
          have hc := (hroot.append (Read.shrLoan rfl rfl (.base rfl rfl))).det hw
          subst hc
          obtain rfl : vis' = false := hvis.elim id id
          refine ⟨tables, _, ht, hroot, ?_⟩
          simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hobs
      | true =>
          simp only [Value.toBC] at hs
          obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn hrchild hhchild hT hs.shrLoan_adt_inv
          obtain ⟨vis', c', hroot, hvis⟩ := hr.cyclicSnapshots_shrLoan tables
          have hc := (hroot.append (Read.shrLoan rfl rfl (.base rfl rfl))).det hw
          subst hc
          refine ⟨tables, _, ht, hroot, ?_⟩
          cases vis' with
          | false => simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hobs
          | true =>
              simp only [Value.toBC]
              exact .shrLoanLeft rfl rfl hobs
  | @enterFakeMutLoan pre endPath source child out α P k hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst source
      simp only [Value.toBC] at hs
      obtain ⟨hd, hsinner⟩ := hs.mutLoan_adt_inv
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (List.mem_append_left _ hh) hT hsinner
      obtain ⟨c', hroot⟩ := hr.cyclicSnapshots_fakeMutLoan tables
      have hc := (hroot.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))).det hw
      subst hc
      refine ⟨tables, _, ht, hroot, ?_⟩
      simp only [Value.toBC]
      exact .mutLoanDeadLeft rfl rfl hd hobs
  | @cyclicMutLoan pre borrowPath endPath source child out vis ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ_f τs P k
      hv hborrow hp ih =>
      intro T T_d c cons αs αs' τs' τsTarget vs ho hn hr hh hT hs
      subst source
      have hchild := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hΩ.bindingsWf hchild
      have hlatest := hΩ.toWellFormed.cml_payload_view hΩ.declsWf hr hborrow
        (latestFuture_mem τ_f τs)
      have hfuture : SharedSubtypeGhostPol D Δ Γ (.pm Γ) (latestFuture τ_f τs)
          (.adt T (αs'.map BC.LftVar.ofOpt) τsTarget) := by
        cases vis with
        | false =>
            simpa only [Value.toBC] using hs
        | true =>
            simp only [Value.toBC] at hs
            exact hs.mutLoan_adt_inv.2
      have hsource := SharedSubtypeMixed.transRule hlatest hfuture
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn hchild
        (List.mem_append_right _ (by simp)) hT hsource
      obtain ⟨href, hi, hbc⟩ := ht.refines hinv
      have hwf : Env.WellFormed D Δ Γ (Ω.cyclicSnapshots tables) := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive.toWellFormed
      obtain ⟨bases, htable⟩ := hwf.snapshot_table
        (by simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive.allLive)
      have hborrowk := hborrow.cyclicSnapshots_cmb tables
      have hentry := htable hborrowk
      have hc := (hborrowk.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))).det hw
      obtain ⟨σ, σs, hrootk⟩ := hr.cyclicSnapshots_cml tables
      have hview := (htable.cml hrootk).1
      obtain ⟨xs, hroot, hle⟩ := hrootk.cyclicSnapshot_cml_shared bases
      rw [htable.decls] at hle
      have hbase : SharedSubtypeGhostPol D Δ Γ (.pm Γ) (bases ℓ)
          (.cons T c τsTarget (T_d.fieldTypes c αs' τsTarget)) := by
        rw [hentry, hc]
        exact hobs
      have hlatest : SharedSubtypeGhostPol D Δ Γ (.pm Γ)
          (latestFuture (bases ℓ) (List.replicate σs.length (bases.lview ℓ) ++ xs))
          (.cons T c τsTarget (T_d.fieldTypes c αs' τsTarget)) := by
        refine .transRule (.of_bc_pm (hle _ _)) ?_
        cases latestFuture_replicate_cases (bases ℓ) (bases.lview ℓ) σs.length with
        | inl he =>
            rw [he]
            exact hbase
        | inr he =>
            rw [he]
            exact .transRule (.of_bc_pm (hview.shared Γ)) hbase
      rw [← Env.cyclicSnapshots_snoc] at hroot
      refine ⟨tables ++ [bases], _, ht.snoc htable, hroot, ?_⟩
      cases vis with
      | false =>
          simpa only [Value.toBC] using hlatest
      | true =>
          simp only [Value.toBC]
          simp only [Value.toBC] at hs
          exact .mutLoanDeadLeft rfl rfl hs.mutLoan_adt_inv.1 hlatest

/-- A finite empty-projection observation through an arbitrary retained graph
    can be exposed by a finite sequence of actual source snapshots. Induction
    follows the given finite PlaceEval derivation, including each cyclic jump;
    no size of a Prop proof or assumed acyclicity measure is used. -/
theorem PlaceEval.snapshot_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval Γ Ω pre v [] k (.adt T c cons αs τs vs) π)
    (hr : EnvRead Ω pre v) (hh : PathElem.cycle ∈ pre.projs)
    (hT : D.HasTypeDecl T T_d)
    (hs : SharedSubtypeGhostPol D Δ Γ (.pm Γ) v.toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    ∃ (tables : List SnapTable) (w : Value),
      Ω.SnapshotTables D Δ Γ tables ∧ EnvRead (Ω.cyclicSnapshots tables) pre w ∧
      SharedSubtypeGhostPol D Δ Γ (.pm Γ) w.toBC (.cons T c τs' (T_d.fieldTypes c αs' τs')) ∧
      Refine D Δ Γ Ω (Ω.cyclicSnapshots tables) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshots tables) ∧
      (Ω.cyclicSnapshots tables).toBC = Ω.toBC := by
  obtain ⟨tables, w, ht, hw, hobs⟩ := hp.snapshot_constructor_aux hinv rfl rfl hr hh hT hs
  obtain ⟨href, hi, hbc⟩ := ht.refines hinv
  exact ⟨tables, w, ht, hw, hobs, href, hi, hbc⟩

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotSeries
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorInitial
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess

@[expose] public section

namespace BorrowCheck.LLBCA

theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_adt_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.adt T αs τs)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.adt T αs τs) := by
  exact ⟨h.mutLoan_adt_dead, .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩

private theorem _root_.BorrowCheck.BC.SharedSubtype.shrLoan_adt_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrLoan α σ) (.adt T αs τs)) :
    BC.SharedSubtype D Δ Γ σ (.adt T αs τs) := by
  exact .transRule (.shrLoanRight rfl rfl (.refl rfl)) h

private theorem _root_.BorrowCheck.BC.SharedSubtype.not_adt_mutBorrow
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ_p σ_c : BC.Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutBorrow α σ_p σ_c) (.adt T αs τs)) : False := by
  have he := h.toShape
  simp only [BC.Value.shape, reduceCtorEq] at he

private theorem _root_.BorrowCheck.BC.SharedSubtype.not_adt_shrBorrow
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.shrBorrow α σ) (.adt T αs τs)) : False := by
  have he := h.toShape
  simp only [BC.Value.shape, reduceCtorEq] at he

private theorem _root_.BorrowCheck.BC.SharedSubtype.not_adt_bot
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {σ : BC.Value} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.bot σ) (.adt T αs τs)) : False := by
  exact h.not_bot_adt

/-- The ordinary-decreasing pass exposes an actual constructor without
    guessing field types or identifying shared views with actual conversion. -/
theorem Value.cyclicSnapshot_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hw : (Value.adt T c cons αs τs vs).WellFormed D Δ Γ Α allow)
    (hb : (Value.adt T c cons αs τs vs).SnapshotBounds D Δ Γ Α bases)
    (hs : BC.SharedSubtype D Δ.toBC Γ
      (Value.adt T c cons αs τs vs).toBC (.adt T αs' τs')) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.adt T c cons αs τs vs).cyclicSnapshot bases true Α).toBC
      (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  have hw' := Value.cyclicSnapshot_wellFormed _ true hD hw hb
  have hr := Value.cyclicSnapshot_repr _ true hD hw hb
  have hd := hr.toBC_sharedSubtype hD hw hw'
  have hfold := BC.SharedSubtype.trans hD hw'.toBC hd hs
  simp only [Value.cyclicSnapshot, Bool.or_true, Value.toBC] at hfold ⊢
  exact hfold.constructor_target hD hT (by
    simpa only [Value.cyclicSnapshot, Bool.or_true, Value.toBC] using hw'.toBC)

/-- Source retained typing and the actual indexed future chain recover every
    selected future as a shared bound on the retained BC image. -/
theorem Env.WellFormed.cml_payload_view
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allow : Bool}
    {π π_b : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {τ_p τ_c τ_f τ_view : BC.Value} {τs : List BC.Value} {v : Value}
    (hΩ : Env.WellFormed D Δ Γ Ω allow) (hD : D.WellFormed)
    (hl : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p τ_c v))
    (hm : τ_view ∈ τ_f :: τs) :
    BC.SharedSubtype D Δ.toBC Γ v.toBC τ_view := by
  obtain ⟨Α, hlw⟩ := hΩ.wellFormed_read hl
  obtain ⟨π_b', β', τ_p', τ_c', v', hb', ht⟩ := hΩ.cmlToCmb hl
  have hπ := hΩ.cmbUnique hb hb'
  subst π_b'
  have heq := hb.det hb'
  cases heq
  obtain ⟨Α_c, hcw⟩ := hΩ.wellFormed_read
    (hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  exact BC.SharedSubtype.trans hD hcw.toBC
    (BC.Subtype.toShared hD ht hcw.toBC)
    ((hlw.2.2.1.mem_subtype hm).toShared hD hlw.2.2.2.1)

private theorem PlaceEval.snapshot_constructor_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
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
      BC.SharedSubtype D Δ.toBC Γ v.toBC (.adt T αs' τs') →
      ∃ tables : List SnapTable,
        Ω.SnapshotTables D Δ Γ tables ∧
        BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshots tables true (Ω.alphaAt Γ pre)).toBC
          (.cons T c τs' (T_d.fieldTypes c αs' τs')) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  induction hp with
  | ifThenElse hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst hv
      have hh' := sharedAdtHead_back hs (by simp only [sharedAdtHead])
      simp only [Value.toBC] at hh'
      split at hh'
      · simp only [sharedAdtHead, Bool.false_eq_true] at hh'
      · simp only [sharedAdtHead, Bool.false_eq_true] at hh'
  | @enterReservedLoan pre endPath source child out res vis ℓ α₀ β₀ α β p f ts P k
      hv hcap hp ih =>
      intro T Td c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst source
      obtain ⟨Α, hw⟩ := hΩ.wellFormed_of_envRead hr
      obtain ⟨β, rfl, hβ⟩ := hw.2.1.live_right β₀ rfl (hΩ.allLive_of_envRead hr).2.2.1
      cases res with
      | false =>
          cases vis with
          | false =>
              exact ((hw.2.2.2.2.2.2.2.2.1 rfl).not_live hβ).elim
          | true =>
              simp only [Value.toBC] at hs
              exact (hs.mutLoan_adt_dead.not_live hβ).elim
      | true =>
          simp only [Value.toBC] at hs
          have hfalse : False := SharedReservedRoot.resLoan (fun hd => hd.not_live hβ) hs
          exact hfalse.elim
  | enterActivatedResBorrow hv hp ih =>
      intro T Td c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst hv
      have hshape := hs.toShape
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
            SharedReservedRoot.resLoan (fun hd => hd.not_live hvr.2.1) hs
          exact hfalse.elim
      | none =>
          have hhead := hwr.2.1
          simp only [BC.Value.WellFormed] at hhead
          have hchildType := hwr.2.2.2.toShared hΩ.declsWf hwr.2.2.1.toBC
          have hchildView : BC.SharedSubtype D Δ.toBC Γ child.toBC (.adt T αs' τs') :=
            .transRule hchildType (.transRule
              (.resLoanDeadRight rfl rfl hwr.1 hhead.1 (hhead.1.symm.trans hhead.2.1)) hs)
          have hchildRead := hr.append (.activatedResLoan rfl rfl (.base rfl rfl))
          have hhchild : PathElem.cycle ∈ (pre ++ [PathElem.loan]).projs :=
            List.mem_append_left _ hh
          obtain ⟨tables, ht, hobs⟩ := ih ho hn hchildRead hhchild hT hchildView
          have hidx : Ω.alphaAt Γ (pre ++ [PathElem.loan]) = Ω.alphaAt Γ pre := by
            rw [Env.alphaAt_append hr]
            rfl
          rw [hidx] at hobs
          obtain ⟨href, hi, hbc⟩ := ht.refines hinv
          have hwf : Env.WellFormedAndLive D Δ Γ (Ω.cyclicSnapshots tables) := by
            simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
          obtain ⟨bases, htable⟩ := hwf.toWellFormed.snapshot_table
          have hpostRead : EnvRead (Ω.cyclicSnapshots tables) (pre ++ [PathElem.loan])
              (child.cyclicSnapshots tables true (Ω.alphaAt Γ pre)) := by
            have h := hchildRead.cyclicSnapshots_retained hhchild tables ht.ctx
            exact hidx ▸ h
          have hpost := Env.wellFormed_read_at hwf.bindingsWf hpostRead
          have hbounds := hwf.toWellFormed.snapshot_bounds_read htable hpostRead
            (hwf.allLive_of_envRead hpostRead)
          have hidx' : (Ω.cyclicSnapshots tables).alphaAt Γ (pre ++ [PathElem.loan]) =
              Ω.alphaAt Γ pre := (hchildRead.alphaAt_snapshots Γ tables).trans hidx
          rw [hidx'] at hpost hbounds
          have hnew := Value.cyclicSnapshot_wellFormed
            (child.cyclicSnapshots tables true (Ω.alphaAt Γ pre)) true hΩ.declsWf hpost hbounds
          have hrepr := Value.cyclicSnapshot_repr
            (child.cyclicSnapshots tables true (Ω.alphaAt Γ pre)) true hΩ.declsWf hpost hbounds
          have hdec := hrepr.toBC_sharedSubtype hΩ.declsWf hpost hnew
          have hobs' := BC.SharedSubtype.transRule hdec hobs
          have ht' := ht.snoc htable
          obtain ⟨href', hi', hbc'⟩ := ht'.refines hinv
          have hwf' : Env.WellFormedAndLive D Δ Γ (Ω.cyclicSnapshots (tables ++ [bases])) := by
            simpa only [Env.consAnonList_nil] using hi'.core.wellFormedAndLive
          have hnewRoot := Env.wellFormed_read_at hwf'.bindingsWf
            (hr.cyclicSnapshots_retained hh (tables ++ [bases]) ht'.ctx)
          refine ⟨tables ++ [bases], ht', ?_⟩
          obtain ⟨f', hf'⟩ := Value.cyclicSnapshots_activatedResLoan tables true
            (Ω.alphaAt Γ pre) α p current none f child
          rw [Value.cyclicSnapshots_snoc, hf', Value.cyclicSnapshot] at hnewRoot ⊢
          simp only [Option.isNone, Bool.true_and, ↓reduceIte] at hnewRoot ⊢
          have hnewHead := hnewRoot.2.1
          simp only [BC.Value.WellFormed] at hnewHead
          simp only [Value.toBC]
          apply BC.SharedSubtype.transRule (.resLoanActivate rfl rfl hnewRoot.1 hnewHead.1
            (hnewHead.1.symm.trans hnewHead.2.1))
          apply BC.SharedSubtype.mutLoanDeadLeft rfl rfl .empty
          exact .transRule ((htable.erase _ _ _).shared (Δ := Δ.toBC) Γ) hobs'
  | base hP hout =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst_vars
      obtain ⟨bases, htable⟩ := hΩ.toWellFormed.snapshot_table
      have hw := Env.wellFormed_read_at hΩ.bindingsWf hr
      have hb := hΩ.toWellFormed.snapshot_bounds_read htable hr (hΩ.allLive_of_envRead hr)
      exact ⟨[bases], .cons rfl htable (.nil rfl),
        Value.cyclicSnapshot_constructor hΩ.declsWf hT hw hb hs⟩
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
  | enterDeadMutBorrow hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst hv
      simp only [Value.toBC] at hs
      exact hs.not_adt_mutBorrow.elim
  | enterDeadShrBorrow hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst hv
      simp only [Value.toBC] at hs
      exact hs.not_adt_shrBorrow.elim
  | enterVirtualBottom hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst hv
      simp only [Value.toBC] at hs
      exact hs.not_adt_bot.elim
  | enterVirtualMutLoan hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst hv
      simp only [Value.toBC] at hs
      have hd := hs.mutLoan_adt_inv.1
      exact (hd.not_live (hΩ.allLive_of_envRead hr).2.1).elim
  | @enterSharedLoan pre endPath source child out vis ℓ α P k hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst source
      have hrchild := hr.append (Read.shrLoan rfl rfl (.base rfl rfl))
      have hhchild : PathElem.cycle ∈ (pre ++ [PathElem.loan]).projs :=
        List.mem_append_left _ hh
      have hidx := Env.alphaAt_append (Γ := Γ) (Q := [PathElem.loan]) hr
      cases vis with
      | false =>
          simp only [Value.toBC] at hs
          obtain ⟨tables, ht, hobs⟩ := ih ho hn hrchild hhchild hT hs
          rw [hidx] at hobs
          refine ⟨tables, ht, ?_⟩
          simpa only [Value.cyclicSnapshots_shrLoan, Value.toBC, Value.alphaAt,
            Bool.false_eq_true, ↓reduceIte] using hobs
      | true =>
          simp only [Value.toBC] at hs
          obtain ⟨tables, ht, hobs⟩ := ih ho hn hrchild hhchild hT hs.shrLoan_adt_inv
          rw [hidx] at hobs
          simp only [Value.alphaAt, ↓reduceIte] at hobs
          refine ⟨tables, ht, ?_⟩
          simp only [Value.cyclicSnapshots_shrLoan, Value.toBC, ↓reduceIte]
          exact .shrLoanLeft rfl rfl hobs
  | @enterFakeMutLoan pre endPath source child out α P k hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ho hn hr hh hT hs
      subst source
      simp only [Value.toBC] at hs
      obtain ⟨hd, hsinner⟩ := hs.mutLoan_adt_inv
      obtain ⟨tables, ht, hobs⟩ := ih ho hn
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (List.mem_append_left _ hh) hT hsinner
      rw [Env.alphaAt_append (Q := [PathElem.loan]) hr] at hobs
      refine ⟨tables, ht, ?_⟩
      simp only [Value.cyclicSnapshots_fakeMutLoan, Value.toBC]
      exact .mutLoanDeadLeft rfl rfl hd hobs
  | @cyclicMutLoan pre borrowPath endPath source child out vis ℓ Α_c α β τ_p τ_c τ_f τs P k
      hv hborrow hp ih =>
      intro T T_d c cons αs αs' τs' τsTarget vs ho hn hr hh hT hs
      subst source
      have hchild := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hΩ.bindingsWf hchild
      have hlatest := hΩ.toWellFormed.cml_payload_view hΩ.declsWf hr hborrow
        (latestFuture_mem τ_f τs)
      have hfuture : BC.SharedSubtype D Δ.toBC Γ (latestFuture τ_f τs)
          (.adt T αs' τsTarget) := by
        cases vis with
        | false =>
            simpa only [Value.toBC] using hs
        | true =>
            simp only [Value.toBC] at hs
            exact hs.mutLoan_adt_inv.2
      have hsource := BC.SharedSubtype.trans hΩ.declsWf hcw.toBC hlatest hfuture
      obtain ⟨tables, ht, hobs⟩ := ih ho hn hchild
        (List.mem_append_right _ (by simp)) hT hsource
      obtain ⟨href, hi, hbc⟩ := ht.refines hinv
      have hwf : Env.WellFormed D Δ Γ (Ω.cyclicSnapshots tables) := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive.toWellFormed
      obtain ⟨bases, htable⟩ := hwf.snapshot_table
      have hentry := htable (hborrow.cyclicSnapshots_cmb tables)
      obtain ⟨newBase, newSuffix, hshape⟩ :=
        Value.cyclicSnapshots_cml tables true vis (Ω.alphaAt Γ pre) ℓ α τ_f τs
      have hpostLoan := hr.cyclicSnapshots_retained hh tables ht.ctx
      rw [hshape] at hpostLoan
      have hview := (htable.cml hpostLoan).1
      rw [Env.alphaAt_append (Q := [PathElem.cycle]) hborrow] at hobs
      have hbase : BC.SharedSubtype D Δ.toBC Γ (bases ℓ)
          (.cons T c τsTarget (T_d.fieldTypes c αs' τsTarget)) := by
        rw [hentry]
        exact hobs
      have hlatest : BC.SharedSubtype D Δ.toBC Γ
          (latestFuture (bases ℓ) (List.replicate newSuffix.length (bases.lview ℓ)))
          (.cons T c τsTarget (T_d.fieldTypes c αs' τsTarget)) := by
        cases latestFuture_replicate_cases (bases ℓ) (bases.lview ℓ) newSuffix.length with
        | inl he =>
            rw [he]
            exact hbase
        | inr he =>
            rw [he]
            exact .transRule (hview.shared Γ) hbase
      refine ⟨tables ++ [bases], ht.snoc htable, ?_⟩
      rw [Value.cyclicSnapshots_snoc, hshape, Value.cyclicSnapshot]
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval Γ Ω pre v [] k (.adt T c cons αs τs vs) π)
    (hr : EnvRead Ω pre v) (hh : PathElem.cycle ∈ pre.projs)
    (hT : D.HasTypeDecl T T_d)
    (hs : BC.SharedSubtype D Δ.toBC Γ v.toBC (.adt T αs' τs')) :
    ∃ tables : List SnapTable,
      Ω.SnapshotTables D Δ Γ tables ∧
      BC.SharedSubtype D Δ.toBC Γ (v.cyclicSnapshots tables true (Ω.alphaAt Γ pre)).toBC
        (.cons T c τs' (T_d.fieldTypes c αs' τs')) ∧
      Refine D Δ Γ Ω (Ω.cyclicSnapshots tables) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshots tables) ∧
      (Ω.cyclicSnapshots tables).toBC = Ω.toBC := by
  obtain ⟨tables, ht, hobs⟩ := hp.snapshot_constructor_aux hinv rfl rfl hr hh hT hs
  obtain ⟨href, hi, hbc⟩ := ht.refines hinv
  exact ⟨tables, ht, hobs, href, hi, hbc⟩

end BorrowCheck.LLBCA

end

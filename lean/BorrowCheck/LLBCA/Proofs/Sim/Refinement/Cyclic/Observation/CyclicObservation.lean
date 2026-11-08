module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotSeries
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorInitial
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA

theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_adt_inv
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {σ : BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : BC.SharedSubtype D Δ Γ (.mutLoan α σ) (.adt T αs τs)) :
    BC.LftDead Γ α ∧ BC.SharedSubtype D Δ Γ σ (.adt T αs τs) := by
  exact ⟨h.mutLoan_adt_dead, .transRule (.sharedMutLoanRight rfl rfl rfl (.refl rfl)) h⟩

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

/-- The ordinary-decreasing pass exposes an actual constructor without
    guessing field types or identifying shared views with actual conversion. -/
theorem Value.cyclicSnapshot_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {bases : SnapTable}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option AdtHeader} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hw : (Value.adt T c cons αs τs vs ηs ζ φ).WellFormed D Δ Γ Α allow)
    (hb : (Value.adt T c cons αs τs vs ηs ζ φ).SnapshotBounds D Δ Γ Α bases)
    (hs : BC.SharedSubtype D Δ.toBC Γ
      (Value.adt T c cons αs τs vs ηs ζ φ).toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    BC.SharedSubtype D Δ.toBC Γ
      ((Value.adt T c cons αs τs vs ηs ζ φ).cyclicSnapshot bases true Α).toBC
      (.cons T c τs' (T_d.fieldTypes c αs' τs' [])) := by
  have hη : ηs = [] := by
    obtain ⟨T_d', hT', -, -, -, -, hcons, hnc, -⟩ := hw
    cases cons with
    | true => exact (hcons rfl).1
    | false =>
        obtain rfl := hT.unique hT'
        exact List.eq_nil_of_length_eq_zero ((hnc rfl).1.trans (by rw [hex]; rfl))
  subst hη
  have hw' := Value.cyclicSnapshot_wellFormed _ true hD hw.to_allowDead hb (fun _ => rfl)
  have hr := Value.cyclicSnapshot_repr _ true hD hw hb
  have hd := hr.toBC_sharedSubtype hD hw hw'
  have hfold := BC.SubtypeM.transRule hd hs
  simp only [Value.cyclicSnapshot, List.isEmpty_nil, Bool.true_or, Bool.and_true, Bool.or_true,
    Value.toBC] at hfold ⊢
  exact BC.SharedSubtype.constructor_target hfold hD hT hex (by
    simpa only [Value.cyclicSnapshot, List.isEmpty_nil, Bool.true_or, Bool.and_true,
      Bool.or_true, Value.toBC] using (hw'.weak hD).toBCWF)

/-- Source retained typing and the actual indexed future chain recover every
    selected future as a shared bound on the retained BC image, in `Env.wfCtx Γ Ω`. -/
theorem Env.WellFormed.cml_payload_viewH
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allow : Bool}
    {π π_b : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f τ_view : BC.Value} {τs : List BC.Value} {v : Value}
    (hΩ : Env.WellFormed D Δ Γ Ω allow)
    (hl : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v))
    (hm : τ_view ∈ τ_f :: τs) :
    BC.SharedSubtype D Δ.toBC (Env.wfCtx Γ Ω) v.toBC τ_view := by
  obtain ⟨Α, hlw⟩ := hΩ.wellFormed_read_wfCtx hl
  obtain ⟨π_b', β', τ_p'_0, τ_p', τ_c'_0, τ_c', v', hb', ht⟩ := hΩ.cmlToCmbH hl
  have hπ := hΩ.cmbUnique hb hb'
  subst π_b'
  have heq := hb.det hb'
  cases heq
  exact BC.SubtypeM.transRule
    (BC.Subtype.toSharedRec ht)
    (BC.Subtype.toSharedRec (hlw.2.2.1.mem_subtype hm))

/-- `Env.WellFormed.cml_payload_viewH`, in a context `Γ'` that `Env.wfCtx Γ Ω` derives. -/
theorem Env.WellFormed.cml_payload_view_le
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allow : Bool}
    {π π_b : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f τ_view : BC.Value} {τs : List BC.Value} {v : Value}
    (hΩ : Env.WellFormed D Δ Γ Ω allow) {Γ' : BC.LftCtx} (hcl : BC.Ctx.Le (Env.wfCtx Γ Ω) Γ')
    (hl : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v))
    (hm : τ_view ∈ τ_f :: τs) :
    BC.SharedSubtype D Δ.toBC Γ' v.toBC τ_view :=
  BorrowCheck.BC.SubtypeM.mono hcl (hΩ.cml_payload_viewH hl hb hm)

/-- `Env.WellFormed.cml_payload_viewH`, lowered to `Γ` through `Env.wfCtx_le_self`. Read off the
    body `Γ ∪ {hidden(Ω), ∅}`. -/
theorem Env.WellFormed.cml_payload_view
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allow : Bool}
    {π π_b : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f τ_view : BC.Value} {τs : List BC.Value} {v : Value}
    (hΩ : Env.WellFormed D Δ Γ Ω allow)
    (hl : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v))
    (hm : τ_view ∈ τ_f :: τs) :
    BC.SharedSubtype D Δ.toBC Γ v.toBC τ_view :=
  hΩ.cml_payload_view_le (Env.wfCtx_le_self Γ Ω) hl hb hm

private theorem Env.hidden_cyclicSnapshots (tables : List SnapTable) (Ω : Env) :
    (Ω.cyclicSnapshots tables).hidden = Ω.hidden := by
  induction tables generalizing Ω with
  | nil => rfl
  | cons bases tables ih =>
      change (Env.cyclicSnapshots tables (Ω.cyclicSnapshot bases)).hidden = _
      rw [ih, Env.cyclicSnapshot, Env.hidden_cyclicSnapshotPrefix]

private theorem PlaceEval.snapshot_constructor_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval (Env.wfCtx Γ Ω) Ω pre v P k out π) :
    ∀ {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
      {αs : Option AdtHeader} {αs' : List (Option Lifetime)}
      {τs τs' : List BC.Value} {vs : List Value} {ηs ζ φ},
      out = .adt T c cons αs τs vs ηs ζ φ →
      P = [] →
      EnvRead Ω pre v → PathElem.cycle ∈ pre.projs →
      D.HasTypeDecl T T_d → T_d.ctorExists c = [] →
      BC.SharedSubtype D Δ.toBC (Env.wfCtx Γ Ω) v.toBC
        (.adt T (αs'.map BC.LftVar.ofOpt) τs') →
      ∃ (tables : List SnapTable) (w : Value),
        Ω.SnapshotTables D Δ Γ tables ∧ EnvRead (Ω.cyclicSnapshots tables) pre w ∧
        BC.SharedSubtype D Δ.toBC (Env.wfCtx Γ Ω) w.toBC
          (.cons T c τs' (T_d.fieldTypes c αs' τs' [])) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  induction hp with
  | ifThenElse hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ζ φ ho hn hr hh hT hex hs
      subst hv
      have hh' := sharedAdtHead_back hs (by simp only [sharedAdtHead])
      simp only [Value.toBC] at hh'
      split at hh'
      · simp only [sharedAdtHead, Bool.false_eq_true] at hh'
      · simp only [sharedAdtHead, Bool.false_eq_true] at hh'
  | @enterReservedLoan pre endPath source child out res vis ℓ α₀ β₀ α β p f ts P k
      hv hcap hp ih =>
      intro T Td c cons αs αs' τs τs' vs ηs ζ φ ho hn hr hh hT hex hs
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
              exact (hs.mutLoan_adt_dead.not_live hβ).elim
      | true =>
          simp only [Value.toBC] at hs
          have hfalse : False := SharedReservedRoot.resLoan (fun hd => hd.not_live hβ) hs
          exact hfalse.elim
  | enterActivatedResBorrow hv hp ih =>
      intro T Td c cons αs αs' τs τs' vs ηs ζ φ ho hn hr hh hT hex hs
      subst hv
      have hshape := hs.toShape
      simp only [Value.toBC, BC.Value.shape, reduceCtorEq] at hshape
  | cyclicResBorrow hv hP hcap hloan hp ih =>
      intro T Td c cons αs αs' τs τs' vs ηs ζ φ ho hn hr hh hT hex hs
      rw [hn] at hP
      cases hP
  | @enterActivatedResLoan pre endPath source child out α β p current f P k hv hp ih =>
      intro T Td c cons αs αs' τs τs' vs ηs ζ φ ho hn hr hh hT hex hs
      subst source
      have hwr := Env.wellFormed_read_at hΩ.bindingsWf hr hΩ.declsWf
      have hvr := hΩ.allLive_of_envRead hr
      simp only [Value.toBC] at hs
      cases β with
      | some β =>
          have hfalse : False :=
            SharedReservedRoot.resLoan (fun hd => hd.not_live hvr.2.1) hs
          exact hfalse.elim
      | none =>
          have hhead := BC.Value.WellFormedL.resLoan_iff.mp hwr.2.1.toL
          have hchildType := hwr.2.2.2.toSharedRec
          have hchildView : BC.SharedSubtype D Δ.toBC (Env.wfCtx Γ Ω) child.toBC
              (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
            .transRule hchildType (.transRule
              (.resLoanDeadRight rfl rfl (by decide) hwr.1 hhead.1
                (hhead.1.symm.trans hhead.2.1)) hs)
          have hchildRead := hr.append (.activatedResLoan rfl rfl (.base rfl rfl))
          have hhchild : PathElem.cycle ∈ (pre ++ [PathElem.loan]).projs :=
            List.mem_append_left _ hh
          obtain ⟨tables, w, ht, hwread, hobs⟩ := ih ho hn hchildRead hhchild hT hex hchildView
          obtain ⟨href, hi, hbc⟩ := ht.refines hinv
          have hwf : Env.WellFormedAndLive D Δ Γ (Ω.cyclicSnapshots tables) := by
            simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
          obtain ⟨bases, htable⟩ := hwf.toWellFormed.snapshot_table hwf.allLive
          obtain ⟨f₁, u, hroot⟩ := hr.cyclicSnapshots_activatedResLoan tables
          have hu := (hroot.append (Read.activatedResLoan rfl rfl (.base rfl rfl))).det hwread
          subst hu
          have hpost := Env.wellFormed_read_at hwf.bindingsWf hwread hwf.declsWf
          have hbounds := hwf.toWellFormed.snapshot_bounds_read htable hwread
            (hwf.allLive_of_envRead hwread) hwf.allLive
          have hidx : (Ω.cyclicSnapshots tables).alphaAt
                (Env.wfCtx Γ (Ω.cyclicSnapshots tables)) (pre ++ [PathElem.loan]) =
              (Ω.cyclicSnapshots tables).alphaAt
                (Env.wfCtx Γ (Ω.cyclicSnapshots tables)) pre := by
            rw [Env.alphaAt_append hroot]
            rfl
          rw [hidx] at hpost
          rw [hidx] at hbounds
          rw [← href.wfCtx_eq hΩ.declsWf] at hobs
          have hnew := Value.cyclicSnapshot_wellFormed u true hΩ.declsWf
            (hpost.to_allowDead hΩ.declsWf)
            hbounds (fun _ => rfl)
          have hrepr := Value.cyclicSnapshot_repr u true hΩ.declsWf hpost hbounds
          have hdec := hrepr.toBC_sharedSubtype hΩ.declsWf hpost hnew
          have hobs' := BC.SubtypeM.transRule hdec hobs
          obtain ⟨r, hrr, hstar⟩ := hroot.cyclicSnapshot bases
          rw [hroot.snapshotPathMode_of_cycle hh, htable.ctx, htable.decls] at hstar
          simp only [Value.cyclicSnapshot, Option.isNone, Bool.true_and, ↓reduceIte] at hstar
          obtain ⟨f', rfl, hf'⟩ := Value.RealizedStar.inv_activatedResLoan hstar
          have ht' := ht.snoc htable
          obtain ⟨href', hi', hbc'⟩ := ht'.refines hinv
          have hwf' : Env.WellFormedAndLive D Δ Γ (Ω.cyclicSnapshots (tables ++ [bases])) := by
            simpa only [Env.consAnonList_nil] using hi'.core.wellFormedAndLive
          rw [← Env.cyclicSnapshots_snoc] at hrr
          have hnewRoot := Env.wellFormed_read_at hwf'.bindingsWf hrr hwf'.declsWf
          rw [href'.wfCtx_eq hΩ.declsWf, ← href.wfCtx_eq hΩ.declsWf] at hnewRoot
          refine ⟨tables ++ [bases], _, ht', hrr, ?_⟩
          rw [← href.wfCtx_eq hΩ.declsWf]
          have hnewHead := BC.Value.WellFormedL.resLoan_iff.mp hnewRoot.2.1.toL
          simp only [Value.toBC]
          apply BC.SubtypeM.transRule (.sharedResLoanActivate rfl rfl rfl hnewRoot.1 hnewHead.1
            (hnewHead.1.symm.trans hnewHead.2.1))
          apply BC.SubtypeM.mutLoanDeadLeft rfl rfl (by decide) .empty
          have hxW := (hnew.weak hΩ.declsWf).toBCWF
          exact .transRule
            ((hf' _ hΩ.declsWf ((htable.erase _ _ _).wellFormed hΩ.declsWf hxW)).2 _)
            (.transRule ((htable.erase _ _ _).shared hΩ.declsWf hxW _) hobs')
  | base hP hout =>
      intro T T_d c cons αs αs' τs τs' vs ηs ζ φ ho hn hr hh hT hex hs
      subst_vars
      obtain ⟨bases, htable⟩ := hΩ.toWellFormed.snapshot_table hΩ.allLive
      have hw := Env.wellFormed_read_at hΩ.bindingsWf hr hΩ.declsWf
      have hb := hΩ.toWellFormed.snapshot_bounds_read htable hr (hΩ.allLive_of_envRead hr)
        hΩ.allLive
      have hsnap := Value.cyclicSnapshot_constructor hΩ.declsWf hT hex hw hb hs
      have hsw := Value.cyclicSnapshot_wellFormed _ true hΩ.declsWf (hw.to_allowDead hΩ.declsWf) hb
        (fun _ => rfl)
      obtain ⟨r, hrr, hstar⟩ := hr.cyclicSnapshot bases
      rw [hr.snapshotPathMode_of_cycle hh, htable.ctx, htable.decls] at hstar
      exact ⟨[bases], r, .cons rfl htable (.nil rfl), hrr,
        .transRule (Value.RealizedStar.toBC_shared hstar _ hΩ.declsWf
          (hsw.weak hΩ.declsWf).toBCWF _) hsnap⟩
  | derefBox hv hP hp ih
  | derefMutBorrow hv hP hk hp ih
  | derefMutBorrowDerefCapa hv hP hk hle hp ih
  | derefPinnedMutBorrow hv hP hk hp ih
  | fieldTuple hv hget hP hp ih
  | fieldAdt hv hget hP hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ζ φ ho hn hr hh hT hex hs
      rw [hn] at hP
      cases hP
  | derefShrBorrow hv hloan hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ζ φ ho hn hr hh hT hex hs
      cases hn
  | enterVirtualBottom hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ζ φ ho hn hr hh hT hex hs
      subst hv
      simp only [Value.toBC] at hs
      exact hs.not_adt_bot.elim
  | enterVirtualMutLoan hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ζ φ ho hn hr hh hT hex hs
      subst hv
      simp only [Value.toBC] at hs
      have hd := (BC.SharedSubtype.mutLoan_adt_inv (α := some _) hs).1
      exact (hd.not_live (hΩ.allLive_of_envRead hr).2.1).elim
  | @enterSharedLoan pre endPath source child out vis ℓ α P k hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ζ φ ho hn hr hh hT hex hs
      subst source
      have hrchild := hr.append (Read.shrLoan rfl rfl (.base rfl rfl))
      have hhchild : PathElem.cycle ∈ (pre ++ [PathElem.loan]).projs :=
        List.mem_append_left _ hh
      cases vis with
      | false =>
          simp only [Value.toBC] at hs
          obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn hrchild hhchild hT hex hs
          obtain ⟨vis', c', hroot, hvis⟩ := hr.cyclicSnapshots_shrLoan tables
          have hc := (hroot.append (Read.shrLoan rfl rfl (.base rfl rfl))).det hw
          subst hc
          obtain rfl : vis' = false := hvis.elim id id
          refine ⟨tables, _, ht, hroot, ?_⟩
          simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hobs
      | true =>
          simp only [Value.toBC] at hs
          obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn hrchild hhchild hT hex hs.shrLoan_adt_inv
          obtain ⟨vis', c', hroot, hvis⟩ := hr.cyclicSnapshots_shrLoan tables
          have hc := (hroot.append (Read.shrLoan rfl rfl (.base rfl rfl))).det hw
          subst hc
          refine ⟨tables, _, ht, hroot, ?_⟩
          cases vis' with
          | false => simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hobs
          | true =>
              simp only [Value.toBC]
              exact .sharedShrLoanLeft rfl rfl rfl hobs
  | @enterFakeMutLoan pre endPath source child out α P k hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ζ φ ho hn hr hh hT hex hs
      subst source
      simp only [Value.toBC] at hs
      obtain ⟨hd, hsinner⟩ := hs.mutLoan_adt_inv
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (List.mem_append_left _ hh) hT hex hsinner
      obtain ⟨c', hroot⟩ := hr.cyclicSnapshots_fakeMutLoan tables
      have hc := (hroot.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))).det hw
      subst hc
      refine ⟨tables, _, ht, hroot, ?_⟩
      simp only [Value.toBC]
      exact .mutLoanDeadLeft rfl rfl (by decide) hd hobs
  | @cyclicMutLoan pre borrowPath endPath source child out vis ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ_f τs P k
      hv hborrow hp ih =>
      intro T T_d c cons αs αs' τs' τsTarget vs ηs ζ φ ho hn hr hh hT hex hs
      subst source
      have hchild := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hΩ.bindingsWf hchild hΩ.declsWf
      have hlatest := hΩ.toWellFormed.cml_payload_viewH hr hborrow
        (latestFuture_mem τ_f τs)
      have hfuture : BC.SharedSubtype D Δ.toBC (Env.wfCtx Γ Ω) (latestFuture τ_f τs)
          (.adt T (αs'.map BC.LftVar.ofOpt) τsTarget) := by
        cases vis with
        | false =>
            simpa only [Value.toBC] using hs
        | true =>
            simp only [Value.toBC] at hs
            exact hs.mutLoan_adt_inv.2
      have hsource := BC.SubtypeM.transRule hlatest hfuture
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn hchild
        (List.mem_append_right _ (by simp)) hT hex hsource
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
      have hbw : (bases ℓ).WellFormed D Δ.toBC := by
        rw [hentry]
        exact ((Env.wellFormed_read_at hwf.bindingsWf hborrowk hΩ.declsWf).2.2.2.1.weak
          hΩ.declsWf).toBCWF
      have hlw := hview.wellFormed hΩ.declsWf hbw
      have hrw : (latestFuture (bases ℓ) (List.replicate σs.length (bases.lview ℓ))).WellFormed
          D Δ.toBC :=
        latestFuture_bcWellFormed hbw fun τ hτ => by
          obtain ⟨-, rfl⟩ := List.mem_replicate.mp hτ
          exact hlw
      have hbase : BC.SharedSubtype D Δ.toBC (Env.wfCtx Γ Ω) (bases ℓ)
          (.cons T c τsTarget (T_d.fieldTypes c αs' τsTarget [])) := by
        rw [hentry, hc]
        exact hobs
      have hlatest : BC.SharedSubtype D Δ.toBC (Env.wfCtx Γ Ω)
          (latestFuture (bases ℓ) (List.replicate σs.length (bases.lview ℓ) ++ xs))
          (.cons T c τsTarget (T_d.fieldTypes c αs' τsTarget [])) := by
        refine .transRule ((hle _ hΩ.declsWf hrw).2 _) ?_
        cases latestFuture_replicate_cases (bases ℓ) (bases.lview ℓ) σs.length with
        | inl he =>
            rw [he]
            exact hbase
        | inr he =>
            rw [he]
            exact .transRule (hview.shared hΩ.declsWf hbw _) hbase
      rw [← Env.cyclicSnapshots_snoc] at hroot
      refine ⟨tables ++ [bases], _, ht.snoc htable, hroot, ?_⟩
      cases vis with
      | false =>
          simpa only [Value.toBC] using hlatest
      | true =>
          simp only [Value.toBC]
          simp only [Value.toBC] at hs
          exact .mutLoanDeadLeft rfl rfl (by decide) hs.mutLoan_adt_inv.1 hlatest

/-- A finite empty-projection observation through an arbitrary retained graph
    can be exposed by a finite sequence of actual source snapshots. Induction
    follows the given finite PlaceEval derivation, including each cyclic jump;
    no size of a Prop proof or assumed acyclicity measure is used. Place evaluation and the
    shared views run in `Γ ∪ {hidden(Ω), ∅}`, as `Place-Base`. -/
theorem PlaceEval.snapshot_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option AdtHeader} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval (Env.wfCtx Γ Ω) Ω pre v [] k (.adt T c cons αs τs vs ηs ζ φ) π)
    (hr : EnvRead Ω pre v) (hh : PathElem.cycle ∈ pre.projs)
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hs : BC.SharedSubtype D Δ.toBC (Env.wfCtx Γ Ω) v.toBC
      (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    ∃ (tables : List SnapTable) (w : Value),
      Ω.SnapshotTables D Δ Γ tables ∧ EnvRead (Ω.cyclicSnapshots tables) pre w ∧
      BC.SharedSubtype D Δ.toBC (Env.wfCtx Γ Ω) w.toBC
        (.cons T c τs' (T_d.fieldTypes c αs' τs' [])) ∧
      Refine D Δ Γ Ω (Ω.cyclicSnapshots tables) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshots tables) ∧
      (Ω.cyclicSnapshots tables).toBC = Ω.toBC := by
  obtain ⟨tables, w, ht, hw, hobs⟩ := hp.snapshot_constructor_aux hinv rfl rfl hr hh hT hex hs
  obtain ⟨href, hi, hbc⟩ := ht.refines hinv
  exact ⟨tables, w, ht, hw, hobs, href, hi, hbc⟩

end BorrowCheck.LLBCA

end

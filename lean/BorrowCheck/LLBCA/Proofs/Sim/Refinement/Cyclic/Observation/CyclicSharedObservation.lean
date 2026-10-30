module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicObservation

@[expose] public section

namespace BorrowCheck.LLBCA

private def Value.placeTransparentChild : Value → Option Value
  | .shrLoan _ _ _ v | .fakeMutLoan _ v | .virtualMutLoan _ _ v _ _ | .ghost v _ => some v
  | .activatedResLoan _ _ _ _ _ v _ | .activatedResBorrow _ _ _ _ v => some v
  | .bot v _ => v
  | _ => none

/-- A mutable loan seen as an ADT through extended subtyping in `ext(Γ)`, in a live
    shared mode, has a dead lifetime. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.mutLoan_adt_dead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (hm : ExtModeLive Γ m) {α : Option Lifetime} {σ : BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan α σ) (.adt T αs τs)) :
    BC.LftDead Γ α := by
  rcases h.mutLoan_source_inv hm with ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, he⟩ |
    ⟨_, _, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨hd, _⟩ | ⟨_, _, _, _, _, he, _⟩ |
    ⟨_, _, _, _, he, _⟩
  case inl => cases he
  case inr.inl => cases he
  case inr.inr.inl => cases he
  case inr.inr.inr.inl => cases he
  case inr.inr.inr.inr.inl => cases he
  case inr.inr.inr.inr.inr.inl => exact hd
  case inr.inr.inr.inr.inr.inr.inl => cases he
  case inr.inr.inr.inr.inr.inr.inr => cases he

/-- A reserved loan seen as an ADT through extended subtyping in `ext(Γ)`, in a live
    shared mode, has a dead future lifetime. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.resLoan_adt_dead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (hm : ExtModeLive Γ m) {α β : Option Lifetime} {p c f : BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resLoan α p c β f) (.adt T αs τs)) :
    BC.LftDead Γ β := by
  by_contra hd
  have hr := ExtReservedRoot.resLoan hm hd h
  simp only [ExtReservedRoot] at hr

/-- `PlaceEval.snapshot_constructor` for an extended shared view in `ext(Γ)`, at a
    constructor without existential lifetimes. -/
theorem PlaceEval.snapshot_constructor_ext
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hm : m.IsShared)
    (hp : PlaceEval Γ Ω pre v [] k (.adt T c cons αs τs vs ηs) π)
    (hr : EnvRead Ω pre v) (hh : PathElem.cycle ∈ pre.projs)
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hs : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m v.toBC
      (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    ∃ (tables : List SnapTable) (w : Value),
      Ω.SnapshotTables D Δ Γ tables ∧ EnvRead (Ω.cyclicSnapshots tables) pre w ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m w.toBC
        (.cons T c τs' (T_d.fieldTypes c αs' τs' [])) ∧
      Refine D Δ Γ Ω (Ω.cyclicSnapshots tables) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshots tables) ∧
      (Ω.cyclicSnapshots tables).toBC = Ω.toBC := by
  -- TODO(exadt-w3): as `PlaceEval.snapshot_constructor`, with the extended
  -- counterparts of its BC shared-subtyping steps (constructor unfolding of an ADT
  -- view, transitivity in `ext(Γ)`, snapshot transport of the view).
  sorry

private theorem SharedSubtypeVT.adt_transparent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {v child : Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ m v (.adt T αs τs))
    (hlive : ExtModeLive Γ m)
    (hal : v.AllValidLifetimes Γ)
    (hc : v.placeTransparentChild = some child) :
    SharedSubtypeVT D Δ Γ m child (.adt T αs τs) := by
  generalize ht : BC.Value.adt T αs τs = τ at h
  induction h with
  | symbolicElim | symbolicSubtype | ifThenElseTrue | ifThenElseFalse =>
      simp_all only [Value.placeTransparentChild, reduceCtorEq]
  | virtualMutLoanSkip hv hs
  | fakeMutLoanSkip hv hs | botEnter hv hs | shrLoanLeft hv hs
  | activatedResLoanSkip hv hs | activatedResBorrowSkip hv hs | ghost hv hs =>
      subst hv ht
      simp only [Value.placeTransparentChild, Option.some.injEq] at hc
      subst child
      exact hs
  | virtualMutLoan hv hle hmem hs =>
      subst hv ht
      exact (not_dead_of_live_le hal.1 hle (hs.mutLoan_adt_dead hlive)).elim
  | virtualMutLoanExists hv hm hle hmem hs =>
      subst hv ht
      exact (hlive.2 _ hm (BC.LftDead.leDead (hs.mutLoan_adt_dead hlive) hle)).elim
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` an ADT or constructor type. Needs the statement generalised
         to a view followed by a BC chain (modes decreasing outwards through the
         SharedSubtype-Lower nodes) and the ADT head inversion of that chain (the `adt`/`cons`
         steps of Cons-Adt, Adt-Struct and the `-View` rules, below loans), with mode liveness
         (`ExtModeLive`). -/
      sorry
  | lit | var | tuple | mutBorrow | mutBorrowExists | cyclicMutBorrow | cyclicMutBorrowExists
  | deadMutBorrow | deadMutBorrowExists | shrBorrow | deadShrBorrow | mutLoan | mutLoanExists
  | cyclicMutLoan | fakeMutLoan | fakeMutLoanExists | shrLoan | box | botBot | adt | adtView
  | cons | bot | mutLoanRight | shrLoanRight | fnPtr =>
      simp_all only [Value.placeTransparentChild, reduceCtorEq]
  | lower hm hle _ ih =>
      have hlive' : ExtModeLive _ (.sharedExists _) :=
        ⟨BC.ExtSubtypeMode.isShared_sharedExists _,
          fun _ h hd => by cases h; exact hlive.2 _ hm (hd.leDead hle)⟩
      exact .lower hm hle (ih hlive' hal hc ht)
  | resLoan | resLoanExists | resBorrow | resBorrowExists | cyclicResLoan | cyclicResLoanExists
  | cyclicResBorrow | cyclicResBorrowExists | activatedResLoan | activatedResBorrow
  | resLoanDeadRight | resBorrowRight =>
      simp_all only [Value.placeTransparentChild, reduceCtorEq]

private theorem SharedSubtypeVT.cml_adt_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {T : String}
    {αs : List (Option BC.LftVar)} {τs' : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ m (.cyclicMutLoan vis ℓ Α_c α τ_f τs) (.adt T αs τs')) :
    ∃ τ_view, τ_view ∈ τ_f :: τs ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ_view (.adt T αs τs') := by
  cases h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv => cases hv
  | cyclicMutLoan hv hm hs =>
      cases hv
      -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan now relates the view through the
      -- pinned relation `pn` (reference 30384077); this helper and its consumer
      -- (`snapshot_constructor_ext`) still expect a single extended-subtyping step. Missing:
      -- their `Pin` counterparts.
      have hs := (sorry : ∀ {Γ' : BC.LftCtx} {m' : BC.ExtSubtypeMode} {a b : BC.Value},
        Pin D Δ (.ext Γ') ∅ m' a b → BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m' a b) hs
      refine ⟨_, hm, BC.ExtSubtype.trans_ext ?_ hs⟩
      refine .mutLoanSame rfl rfl (BC.ExtLftCtx.notForbidden_ext _ _) ?_
      rw [BC.ExtLftCtx.seal_ext]
      exact BC.ExtSubtype.refl_ext _
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` an ADT or constructor type. Needs the statement generalised
         to a view followed by a BC chain (modes decreasing outwards through the
         SharedSubtype-Lower nodes) and the ADT head inversion of that chain (the `adt`/`cons`
         steps of Cons-Adt, Adt-Struct and the `-View` rules, below loans), with mode liveness
         (`ExtModeLive`). -/
      sorry
  | lit | var | tuple | mutBorrow | mutBorrowExists | cyclicMutBorrow | cyclicMutBorrowExists
  | deadMutBorrow | deadMutBorrowExists | shrBorrow | deadShrBorrow
  | mutLoan | mutLoanExists | virtualMutLoan | virtualMutLoanExists | fakeMutLoan
  | fakeMutLoanExists | virtualMutLoanSkip
  | fakeMutLoanSkip | shrLoan | box | botBot | botEnter | adt | adtView | cons | bot
  | shrLoanLeft | mutLoanRight | shrLoanRight | fnPtr =>
      simp_all only [reduceCtorEq]
  | resLoan | resLoanExists | resBorrow | resBorrowExists | cyclicResLoan | cyclicResLoanExists
  | cyclicResBorrow | cyclicResBorrowExists | activatedResLoan
  | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
  | resLoanDeadRight | resBorrowRight | ghost => simp_all only [reduceCtorEq]
  | lower hm hle hs =>
      -- TODO(exadt-w3): SharedSubtype-Lower case: needs the lemma recursively for the inner view in `shared-exists(ρ)` (same value and type), and the extended step it yields in `shared-exists(ρ)` lowered to `shared-exists(ρ')`; this `cases`-based inversion cannot do it.
      sorry

private theorem SharedSubtypeVT.resLoan_not_adt
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value} {current : Value}
    {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (hlive : ExtModeLive Γ m)
    (hl : BC.LftLive Γ β₀)
    (h : SharedSubtypeVT D Δ Γ m (.resLoan res ℓ α₀ α p current vis β₀ β f ts)
      (.adt T αs τs)) :
    False := by
  generalize hv₀ : Value.resLoan res ℓ α₀ α p current vis β₀ β f ts = v at h
  generalize ht₀ : BC.Value.adt T αs τs = τ at h
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      subst hv₀
      cases hv
  | resLoan hv ha hb hp hc hm hs =>
      subst hv₀ ht₀
      cases hv
      exact (BC.LftDead.leDead (hs.resLoan_adt_dead hlive) hb).not_live hl
  | resLoanExists hv hmρ _ ha hb hp hc hm hs =>
      subst hv₀ ht₀
      cases hv
      exact hlive.2 _ hmρ (BC.LftDead.leDead (hs.resLoan_adt_dead hlive) hb)
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` an ADT or constructor type. Needs the statement generalised
         to a view followed by a BC chain (modes decreasing outwards through the
         SharedSubtype-Lower nodes) and the ADT head inversion of that chain (the `adt`/`cons`
         steps of Cons-Adt, Adt-Struct and the `-View` rules, below loans), with mode liveness
         (`ExtModeLive`). -/
      sorry
  | var | lit | tuple | box | mutBorrow | mutBorrowExists | deadMutBorrow | deadMutBorrowExists
  | shrBorrow | deadShrBorrow | mutLoan | mutLoanExists | cyclicMutBorrow | cyclicMutBorrowExists
  | cyclicMutLoan | virtualMutLoan | virtualMutLoanExists | fakeMutLoan | fakeMutLoanExists
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | botBot | botEnter | shrLoanLeft | adt | adtView | cons | resBorrow | resBorrowExists
  | cyclicResLoan | cyclicResLoanExists | cyclicResBorrow | cyclicResBorrowExists
  | activatedResLoan | activatedResBorrow | activatedResLoanSkip | activatedResBorrowSkip
  | bot | mutLoanRight | shrLoanRight
  | resLoanDeadRight | resBorrowRight | fnPtr | ghost => simp_all only [reduceCtorEq]
  | lower hm hle _ ih =>
      have hlive' : ExtModeLive _ (.sharedExists _) :=
        ⟨BC.ExtSubtypeMode.isShared_sharedExists _,
          fun _ h hd => by cases h; exact hlive.2 _ hm (hd.leDead hle)⟩
      exact ih hlive' hl hv₀ ht₀

private theorem SharedSubtypeVT.ifThenElse_not_adt
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {s : SymbolId} {b : Bool} {child : Value} {other₀ other : BC.Value}
    {T : String} {αs : List (Option BC.LftVar)} {τs : List BC.Value}
    (h : SharedSubtypeVT D Δ Γ m (.ifThenElse s b child other₀ other) (.adt T αs τs)) :
    False := by
  generalize hv₀ : Value.ifThenElse s b child other₀ other = v at h
  generalize ht₀ : BC.Value.adt T αs τs = τ at h
  induction h with
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with `τ₁ ≤ τ` in
         `shared-exists(ρ^?)`, `τ` an ADT or constructor type. Needs the statement generalised
         to a view followed by a BC chain (modes decreasing outwards through the
         SharedSubtype-Lower nodes) and the ADT head inversion of that chain (the `adt`/`cons`
         steps of Cons-Adt, Adt-Struct and the `-View` rules, below loans), with mode liveness
         (`ExtModeLive`). -/
      sorry
  | var | lit | tuple | box | mutBorrow | mutBorrowExists | deadMutBorrow
  | deadMutBorrowExists | shrBorrow | deadShrBorrow | mutLoan | mutLoanExists
  | cyclicMutBorrow | cyclicMutBorrowExists | cyclicMutLoan
  | virtualMutLoan | virtualMutLoanExists | fakeMutLoan | fakeMutLoanExists
  | virtualMutLoanSkip | fakeMutLoanSkip | shrLoan
  | botBot | botEnter | shrLoanLeft | adt | adtView | cons | resLoan | resLoanExists
  | resBorrow | resBorrowExists | cyclicResLoan | cyclicResLoanExists
  | cyclicResBorrow | cyclicResBorrowExists | activatedResLoan | activatedResBorrow
  | activatedResLoanSkip | activatedResBorrowSkip | bot | mutLoanRight
  | shrLoanRight | resLoanDeadRight | resBorrowRight | symbolicElim
  | symbolicSubtype | ifThenElseTrue | ifThenElseFalse | fnPtr | ghost =>
      simp_all only [reduceCtorEq]
  | lower _ _ _ ih => exact ih hv₀ ht₀

private theorem PlaceEval.snapshot_shared_constructor_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlive : ExtModeLive Γ m)
    (hp : PlaceEval Γ Ω pre v P k out π) :
    ∀ {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
      {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
      {τs τs' : List BC.Value} {vs : List Value} {ηs : List Lifetime},
      out = .adt T c cons αs τs vs ηs →
      P = [] → EnvRead Ω pre v → D.HasTypeDecl T T_d → T_d.ctorExists c = [] →
      SharedSubtypeVT D Δ Γ m v (.adt T (αs'.map BC.LftVar.ofOpt) τs') →
      ∃ (tables : List SnapTable) (w : Value),
        Ω.SnapshotTables D Δ Γ tables ∧ EnvRead (Ω.cyclicSnapshots tables) pre w ∧
        SharedSubtypeVT D Δ Γ m w (.cons T c τs' (T_d.fieldTypes c αs' τs' [])) := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  induction hp with
  | ifThenElse hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      subst hv
      exact hs.ifThenElse_not_adt.elim
  | enterReservedLoan hv hk hp ih =>
      intro T Td c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      subst hv
      exact (hs.resLoan_not_adt hlive (hΩ.allLive_of_envRead hr).2.2.1).elim
  | enterActivatedResLoan hv hp ih =>
      intro T Td c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      subst hv
      have hs' := hs.adt_transparent hlive (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.activatedResLoan rfl rfl (.base rfl rfl))) hT hex hs'
      obtain ⟨f₁, c₁, hroot⟩ := hr.cyclicSnapshots_activatedResLoan tables
      have hc := (hroot.append (Read.activatedResLoan rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .activatedResLoanSkip rfl hobs⟩
  | enterGhost hv hp ih =>
      intro T Td c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      subst hv
      have hs' := hs.adt_transparent hlive (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.ghost rfl rfl (.base rfl rfl))) hT hex hs'
      obtain ⟨c₁, hroot⟩ := hr.cyclicSnapshots_ghost tables
      have hc := (hroot.append (Read.ghost rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .ghost rfl hobs⟩
  | enterActivatedResBorrow hv hp ih =>
      intro T Td c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      subst hv
      have hs' := hs.adt_transparent hlive (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.activatedResBorrow rfl rfl (.base rfl rfl))) hT hex hs'
      obtain ⟨p₁, c₁, hroot⟩ := hr.cyclicSnapshots_activatedResBorrow tables
      have hc := (hroot.append (Read.activatedResBorrow rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .activatedResBorrowSkip rfl hobs⟩
  | cyclicResBorrow hv hP hk hl hp ih =>
      intro T Td c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      rw [hn] at hP
      cases hP
  | base hP hout =>
      intro T T_d c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      subst_vars
      exact ⟨[], _, .nil rfl, hr, hs.adt_constructor hT hex⟩
  | derefBox hv hP hp ih
  | derefMutBorrow hv hP hk hp ih
  | derefMutBorrowDerefCapa hv hP hk hle hp ih
  | fieldTuple hv hget hP hp ih
  | fieldAdt hv hget hP hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      rw [hn] at hP
      cases hP
  | derefShrBorrow hv hloan hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      cases hn
  | enterVirtualBottom hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      subst hv
      have hs' := hs.adt_transparent hlive (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.bot rfl rfl (.base rfl rfl))) hT hex hs'
      obtain ⟨c₁, hroot⟩ := hr.cyclicSnapshots_bot tables
      have hc := (hroot.append (Read.bot rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .botEnter rfl hobs⟩
  | enterVirtualMutLoan hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      subst hv
      have hs' := hs.adt_transparent hlive (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl))) hT hex hs'
      obtain ⟨c₁, τs₁, hroot⟩ := hr.cyclicSnapshots_virtualMutLoan tables
      have hc := (hroot.append (Read.virtualMutLoan rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .virtualMutLoanSkip rfl hobs⟩
  | enterSharedLoan hv hk hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      subst hv
      have hs' := hs.adt_transparent hlive (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.shrLoan rfl rfl (.base rfl rfl))) hT hex hs'
      obtain ⟨vis₁, c₁, hroot, -⟩ := hr.cyclicSnapshots_shrLoan tables
      have hc := (hroot.append (Read.shrLoan rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .shrLoanLeft rfl hobs⟩
  | enterFakeMutLoan hv hp ih =>
      intro T T_d c cons αs αs' τs τs' vs ηs ho hn hr hT hex hs
      subst hv
      have hs' := hs.adt_transparent hlive (hΩ.allLive_of_envRead hr) rfl
      obtain ⟨tables, w, ht, hw, hobs⟩ := ih ho hn
        (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))) hT hex hs'
      obtain ⟨c₁, hroot⟩ := hr.cyclicSnapshots_fakeMutLoan tables
      have hc := (hroot.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))).det hw
      subst hc
      exact ⟨tables, _, ht, hroot, .fakeMutLoanSkip rfl hobs⟩
  | @cyclicMutLoan pre borrowPath endPath source child out vis ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ_f τs P k
      hv hborrow hp ih =>
      intro T T_d c cons αs αs' τs' τsTarget vs ηs ho hn hr hT hex hs
      subst source
      obtain ⟨τ_view, hmem, hview⟩ := hs.cml_adt_future
      have hchild := hborrow.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hbase := hΩ.toWellFormed.cml_payload_view hr hborrow hmem
      have hsource := BC.ExtSubtype.trans_ext (BC.SharedSubtype.toExt hlive.1 hbase) hview
      subst P
      subst out
      obtain ⟨tables, w, ht, hw, hobs, href, hi, hbc⟩ :=
        hp.snapshot_constructor_ext hinv hlive.1 hchild
          (List.mem_append_right _ (by simp)) hT hex hsource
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
      refine .cyclicMutLoan (β := none) rfl (List.mem_cons_self) (.of_ext ?_)
      refine BC.ExtSubtype.trans_ext
        (.mutLoanDeadLeft rfl rfl hlive.1.ne_fnptr .empty (BC.ExtSubtype.refl_ext _)) ?_
      rw [hentry, hc]
      exact hobs

/-- Finite shared-view constructor preparation, including live-current cyclic
    loans. Only the retained-payload recursive call uses a BC-image premise;
    the starting value needs genuine SharedSubtypeVT support, not image
    equality. The original constructor index is fixed throughout. -/
theorem PlaceEval.snapshot_shared_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlive : ExtModeLive Γ m)
    (hp : PlaceEval Γ Ω pre v [] k (.adt T c cons αs τs vs ηs) π)
    (hr : EnvRead Ω pre v) (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hs : SharedSubtypeVT D Δ Γ m v (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    ∃ (tables : List SnapTable) (w : Value),
      Ω.SnapshotTables D Δ Γ tables ∧ EnvRead (Ω.cyclicSnapshots tables) pre w ∧
      SharedSubtypeVT D Δ Γ m w (.cons T c τs' (T_d.fieldTypes c αs' τs' [])) ∧
      Refine D Δ Γ Ω (Ω.cyclicSnapshots tables) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshots tables) ∧
      (Ω.cyclicSnapshots tables).toBC = Ω.toBC := by
  obtain ⟨tables, w, ht, hw, hobs⟩ := hp.snapshot_shared_constructor_aux hinv hlive rfl rfl hr hT hex hs
  obtain ⟨href, hi, hbc⟩ := ht.refines hinv
  exact ⟨tables, w, ht, hw, hobs, href, hi, hbc⟩

end BorrowCheck.LLBCA

end

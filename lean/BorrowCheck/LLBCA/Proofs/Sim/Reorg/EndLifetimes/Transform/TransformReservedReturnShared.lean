module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturn

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem SharedSubtypeVT.cut_crb_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {Α : BC.LftSet} {ℓ : LoanId} {β₀ : Lifetime} {m : BC.ExtSubtypeMode}
    {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).WellFormed D Δ Γ₀ Α true)
    (hd : BC.LftDead Γ₀ (some β₀))
    (h : SharedSubtypeVT D Δ Γ m v τ) :
    m.IsShared → v = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts → BC.Ctx.Le Γ₀ Γ →
      SharedSubtypeVT D Δ Γ m (.deadMutBorrow none f₀ f p (latestFuture p ts) []) τ := by
  have hcompat : BC.Compat D (Value.deadMutBorrow none f₀ f p (latestFuture p ts) []).toBC
      (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv | ghost hv =>
      intro hm he hΓ
      cases hv
      cases he
  | cyclicResBorrow hv ht hge hmem hc hs =>
      intro hm he hΓ
      subst he
      cases hv
      have hp := ((BC.ExtSubtype.regular_to_shared hm.strict_isShared
        (subtypeSequence.mem_subtype hw.2.2.2.2.1 hmem)).shared_change_alpha
          hm.strict_isShared ∅).mono_ext hD hΓ hw.2.2.2.2.2.2.1
      have hβ' := (hΓ.lftDead hd).leDead hge
      exact .deadMutBorrow rfl ht (.deadLe hβ') hc
        (Pin.of_ext (BC.ExtSubtype.trans_ext hp hs))
  | cyclicResBorrowExists hv ht hρ hge hmem hc hs =>
      intro hm he hΓ
      subst he
      cases hv
      have hp := ((BC.ExtSubtype.regular_to_shared hm.strict_isShared
        (subtypeSequence.mem_subtype hw.2.2.2.2.1 hmem)).shared_change_alpha
          hm.strict_isShared ∅).mono_ext hD hΓ hw.2.2.2.2.2.2.1
      have hdead := hΓ.lftDead hd
      exact .deadMutBorrowExists rfl ht hρ (.deadLe (hdead.leDead hge)) hc
        (Pin.of_ext (BC.ExtSubtype.trans_ext
          (.mutBorrow rfl rfl (.deadLe hdead)
            ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
            (by rw [BC.ExtLftCtx.seal_ext]; exact BC.ExtSubtype.refl_ext _)
            (hp.shared_change_alpha hm.strict_isShared _)) hs))
  | mutLoanRight ht hs ih =>
      intro hm he hΓ
      exact .mutLoanRight ht (ih BC.ExtSubtypeMode.isShared_sharedStrict he
        (by rw [LftCtx.kill_toLftCtx]; exact hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | mutLoanRightExists ht hρ hinner hsub ih =>
      intro hm he hΓ
      exact .mutLoanRightExists ht hρ (ih hm he hΓ) hsub
  | resBorrowRightExists ht hρ hinner hsub ih =>
      intro hm he hΓ
      exact .resBorrowRightExists ht hρ (ih hm he hΓ) hsub
  | shrLoanRight ht hs ih =>
      intro hm he hΓ
      exact .shrLoanRight ht (ih hm he hΓ)
  | resLoanDeadRight ht hdead hpc hcf hs ih =>
      intro hm he hΓ
      exact .resLoanDeadRight ht hdead hpc hcf (ih hm he hΓ)
  | resBorrowRight ht hs ih =>
      intro hm he hΓ
      exact .resBorrowRight ht (ih hm he hΓ)
  | bot ht hc =>
      intro hm he hΓ
      cases he
      exact .bot ht (hcompat.trans hc)
  | lit hv | var hv | tuple hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resBorrow hv | resBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv
  | cyclicResLoan hv | cyclicResLoanExists hv
  | activatedResLoan hv | activatedResLoanSkip hv | shrLoan hv | box hv | botBot hv
  | botEnter hv | adt hv | adtView hv | cons hv | shrLoanLeft hv | fnPtr hv =>
      intro hm he hΓ
      cases hv
      cases he

theorem Value.SharedTransform.cut_cyclicResBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value} (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).WellFormed D Δ Γ Α true)
    (hd : BC.LftDead Γ (some β₀)) :
    Value.SharedTransform D Δ Γ (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)
      (.deadMutBorrow none f₀ f p (latestFuture p ts) []) := by
  have hn : (Value.deadMutBorrow none f₀ f p (latestFuture p ts) []).WellFormed D Δ Γ ∅ true :=
    ⟨hw.2.2.1, .empty, hw.2.2.2.2.2.1,
      BC.Value.WellFormed.latestFuture hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2,
      hw.2.2.2.1,
      Pin.of_ext ((BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict
          hw.2.2.2.2.1.baseToLatest).shared_change_alpha
          BC.ExtSubtypeMode.isShared_sharedStrict ∅),
      hw.2.2.2.2.2.2.1⟩
  refine {
    sourceWf := ⟨Α, hw⟩
    targetWf := ⟨∅, hn⟩
    shape := by simp only [Value.toBC, BC.Value.shape]
    sharedView := fun hm hΓ hs => hs.cut_crb_view hD hw hd hm rfl hΓ
    placeDeref := ?_ }
  intro Ω π π_out Q δ out hδ hp
  cases hp with
  | ifThenElse hv => cases hv
  | base hQ ho =>
      cases ho
      exact ⟨_, π, .base hQ rfl,
        fun _ => ⟨⟨∅, hn⟩, fun hm hs => hs.cut_crb_view hD hw hd hm rfl (.refl Γ)⟩⟩
  | cyclicResBorrow hv hQ hcap hl hi =>
      cases hv
      rcases hcap with hm | hi | hn | ⟨γ, he, hle⟩
      · cases hm
      · cases hi
      · cases hn
      · cases he
        exact ((BC.LftDead.leDead hd hle).not_live hδ).elim
  | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
  | enterSharedLoan hv | enterVirtualMutLoan hv
  | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
  | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
  | enterGhost hv => cases hv

private theorem SharedSubtypeVT.return_crl_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {Α : BC.LftSet} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {m : BC.ExtSubtypeMode}
    {β'_l : Option Lifetime} {f : BC.Value} {ts : List BC.Value} {current returned v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f ts current).WellFormed D Δ Γ₀ Α true)
    (hwReturned : returned.WellFormed D Δ Γ₀ Α true)
    (hto : returned.toBC = latestFuture f ts)
    (hviews : ∀ σ ∈ f :: ts, SharedSubtypeVT D Δ Γ₀ .sharedStrict returned σ)
    (h : SharedSubtypeVT D Δ Γ m v τ) :
    m.IsShared → v = .cyclicResLoan vis ℓ Α_c β₀ β_l f ts current → BC.Ctx.Le Γ₀ Γ →
      SharedSubtypeVT D Δ Γ m (if vis then .fakeMutLoan β'_l returned else returned) τ := by
  have hwNew : (if vis then Value.fakeMutLoan β'_l returned else returned).WellFormed D Δ Γ₀ Α true := by
    cases vis with
    | false => exact hwReturned
    | true => exact hwReturned
  have hshape : (if vis then Value.fakeMutLoan β'_l returned else returned).toBC.shape =
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f ts current).toBC.shape := by
    cases vis with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
    | true => simp only [↓reduceIte, Value.toBC, hto, BC.Value.shape]
  have hcompat : BC.Compat D
      (if vis then Value.fakeMutLoan β'_l returned else returned).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f ts current).toBC :=
    BC.Compat.ofShapeRec hwNew.toBC hw.toBC (hwNew.weak hD).toBC_closed (hw.weak hD).toBC_closed
      hshape
  have hbase : ∀ σ ∈ f :: ts,
      SharedSubtypeVT D Δ Γ₀ .sharedStrict
        (if vis then .fakeMutLoan β'_l returned else returned) σ := by
    intro σ hσ
    cases vis with
    | false => exact hviews σ hσ
    | true => exact .fakeMutLoanSkip rfl (hviews σ hσ)
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv | ghost hv =>
      intro hm he hΓ
      cases hv
      cases he
  | cyclicResLoan hv hle hmem hs =>
      intro hm he hΓ
      cases hv
      cases he
      refine SharedSubtypeVT.trans hm hD hwNew (Γs := Γ)
        (Value.sharedHiddenConstraints_hyp_cases hm (fun ρ hρ => by
          /- TODO(exadt-w3): S-ADT. The returned value is seen in `m = shared-exists(ρ)`
             through its cyclic reserved loan; `SharedSubtypeVT.trans` needs its recorded
             constraints `shared_hidden_constraints(Γ, m, ·)` in the view context, which this
             proof does not carry. -/
          sorry)) ?_ hs
      exact .mutLoanRight rfl ((hbase _ hmem).mono_of_wf hD hwNew
        (by rw [LftCtx.kill_toLftCtx]; exact hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | cyclicResLoanExists hv hρ hle hmem hs =>
      intro hm he hΓ
      cases hv
      cases he
      refine SharedSubtypeVT.trans hm hD hwNew (Γs := Γ)
        (Value.sharedHiddenConstraints_hyp_cases hm (fun ρ hρ => by
          /- TODO(exadt-w3): S-ADT. The returned value is seen in `m = shared-exists(ρ)`
             through its cyclic reserved loan; `SharedSubtypeVT.trans` needs its recorded
             constraints `shared_hidden_constraints(Γ, m, ·)` in the view context, which this
             proof does not carry. -/
          sorry)) ?_ hs
      exact .mutLoanRight rfl ((hbase _ hmem).mono_of_wf hD hwNew
        (by rw [LftCtx.kill_toLftCtx]; exact hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | mutLoanRight ht hs ih =>
      intro hm he hΓ
      exact .mutLoanRight ht (ih BC.ExtSubtypeMode.isShared_sharedStrict he
        (by rw [LftCtx.kill_toLftCtx]; exact hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | mutLoanRightExists ht hρ hinner hsub ih =>
      intro hm he hΓ
      exact .mutLoanRightExists ht hρ (ih hm he hΓ) hsub
  | resBorrowRightExists ht hρ hinner hsub ih =>
      intro hm he hΓ
      exact .resBorrowRightExists ht hρ (ih hm he hΓ) hsub
  | shrLoanRight ht hs ih =>
      intro hm he hΓ
      exact .shrLoanRight ht (ih hm he hΓ)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro hm he hΓ
      exact .resLoanDeadRight ht hd hpc hcf (ih hm he hΓ)
  | resBorrowRight ht hs ih =>
      intro hm he hΓ
      exact .resBorrowRight ht (ih hm he hΓ)
  | bot ht hc =>
      intro hm he hΓ
      cases he
      exact .bot ht (hcompat.trans hc)
  | lit hv | var hv | tuple hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resBorrow hv | resBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv
  | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResLoan hv | activatedResLoanSkip hv | shrLoan hv | box hv | botBot hv
  | botEnter hv | adt hv | adtView hv | cons hv | shrLoanLeft hv | fnPtr hv =>
      intro hm he hΓ
      cases hv
      cases he

theorem Value.SharedTransform.return_cyclicResLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β'_l : Option Lifetime} {f : BC.Value} {ts : List BC.Value} {current returned : Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f ts current).WellFormed D Δ Γ Α true)
    (hwReturned : returned.WellFormed D Δ Γ Α true)
    (hto : returned.toBC = latestFuture f ts)
    (hviews : ∀ σ ∈ f :: ts, SharedSubtypeVT D Δ Γ .sharedStrict returned σ) :
    Value.SharedTransform D Δ Γ (.cyclicResLoan vis ℓ Α_c β₀ β_l f ts current)
      (if vis then .fakeMutLoan β'_l returned else returned) := by
  have hwNew : (if vis then Value.fakeMutLoan β'_l returned else returned).WellFormed D Δ Γ Α true := by
    cases vis with
    | false => exact hwReturned
    | true => exact hwReturned
  refine {
    sourceWf := ⟨Α, hw⟩
    targetWf := ⟨Α, hwNew⟩
    shape := ?_
    sharedView := fun hm hΓ hs => hs.return_crl_view hD hw hwReturned hto hviews hm rfl hΓ
    placeDeref := ?_ }
  · cases vis with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
    | true => simp only [↓reduceIte, Value.toBC, hto, BC.Value.shape]
  · intro Ω π π_out Q δ out hδ hp
    cases hp with
    | ifThenElse hv => cases hv
    | base hQ ho =>
        cases ho
        exact ⟨_, π, .base hQ rfl,
          fun _ => ⟨⟨Α, hwNew⟩,
            fun hm hs => hs.return_crl_view hD hw hwReturned hto hviews hm rfl (.refl Γ)⟩⟩
    | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv
    | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv | enterGhost hv => cases hv

private def returnValueEnv (v : Value) : Env := ⟨[.binding (.named "value") v]⟩

private theorem returnValueEnv_bindings {D Δ Γ v} {Α : BC.LftSet}
    (hw : v.WellFormed D Δ Γ Α true) :
    ∀ b ∈ (returnValueEnv v).bindings, b.2.WellFormed D Δ Γ Α true := by
  intro b hb
  change b ∈ [(BC.Binder.named "value", v)] at hb
  obtain rfl := List.mem_singleton.mp hb
  exact hw

private theorem returnValueEnv_read {source v : Value} {P : PathElems} (hr : Read source P v) :
    EnvRead (returnValueEnv source) ⟨0, P⟩ v := .base rfl hr

private theorem returnValueEnv_read_inv {source v : Value} {P : PathElems}
    (hr : EnvRead (returnValueEnv source) ⟨0, P⟩ v) : Read source P v := by
  cases hr with
  | @base root hl hi =>
      have he : root = source := Option.some.inj hl.symm
      subst root
      exact hi

private theorem returnValueEnv_write {source target new : Value} {P : PathElems}
    (hw : Write source P new target) :
    EnvWrite (returnValueEnv source) ⟨0, P⟩ new (returnValueEnv target) := .base rfl hw rfl

theorem EnvWrite.return_targetRoot_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω')
    {Α₀ : BC.LftSet} (hbindings : ∀ b ∈ Ω'.bindings, b.2.WellFormed D Δ Γ Α₀ true)
    {root target : Value} (hl : Ω.lookup π.pos = some root)
    (hv : Write root π.projs new target) (hD : D.WellFormed := by assumption) :
    ∃ Α, target.WellFormed D Δ Γ Α true := by
  have hw' : EnvWrite Ω π new (Ω.update π.pos target) := .base hl hv rfl
  have he := EnvWrite.det hw hw'
  have hr : EnvRead Ω' ⟨π.pos, []⟩ target := by
    rw [he]
    exact .base (Env.lookup_update_self hl) (.base rfl rfl)
  exact Env.wellFormed_read_of_bindings hbindings hr

theorem Write.sharedLoanTarget_shared {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target old new : Value} {P Q : PathElems}
    {vis : Bool} {k : LoanId} {a : Option Lifetime} {inner : Value}
    {Α Α' : BC.LftSet} (hD : D.WellFormed) (hs : source.WellFormed D Δ Γ Α true)
    (ht : target.WellFormed D Δ Γ Α' true) (hold : Read source P old)
    (hw : Write source P new target) (hlocal : Value.SharedTransform D Δ Γ old new)
    (hr : Read source Q (.shrLoan vis k a inner)) (hn : ¬ P <+: Q) :
    ∃ inner', Read target Q (.shrLoan vis k a inner') ∧ Value.SharedTransform D Δ Γ inner inner' := by
  have he := returnValueEnv_write hw
  obtain ⟨inner', hr', hp⟩ := he.sharedLoanTarget_outside hD (returnValueEnv_bindings hs)
    (returnValueEnv_read hold) hlocal
    (he.return_targetRoot_wf (returnValueEnv_bindings ht)) (returnValueEnv_read hr) (fun h => hn h.2)
  exact ⟨inner', returnValueEnv_read_inv hr', hp⟩

theorem Write.cmbTarget_shared {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target old new : Value} {P Q : PathElems}
    {k : LoanId} {a : Option Lifetime} {p₀ p c₀ c : BC.Value} {inner : Value}
    {Α Α' : BC.LftSet} (hD : D.WellFormed) (hs : source.WellFormed D Δ Γ Α true)
    (ht : target.WellFormed D Δ Γ Α' true) (hold : Read source P old)
    (hw : Write source P new target) (hlocal : Value.SharedTransform D Δ Γ old new)
    (hr : Read source Q (.cyclicMutBorrow k Α_c a p₀ p c₀ c inner)) (hn : ¬ P <+: Q) :
    ∃ inner', Read target Q (.cyclicMutBorrow k Α_c a p₀ p c₀ c inner') ∧
      Value.SharedTransform D Δ Γ inner inner' := by
  have he := returnValueEnv_write hw
  obtain ⟨inner', hr', hp⟩ := he.cyclicMutBorrowTarget_outside hD (returnValueEnv_bindings hs)
    (returnValueEnv_read hold) hlocal
    (he.return_targetRoot_wf (returnValueEnv_bindings ht)) (returnValueEnv_read hr) (fun h => hn h.2)
  exact ⟨inner', returnValueEnv_read_inv hr', hp⟩

theorem Write.crlTarget_shared {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target old new : Value} {P Q : PathElems}
    {vis : Bool} {k : LoanId} {b₀ b : Lifetime} {f : BC.Value} {ts : List BC.Value} {inner : Value}
    {Α Α' : BC.LftSet} (hD : D.WellFormed) (hs : source.WellFormed D Δ Γ Α true)
    (ht : target.WellFormed D Δ Γ Α' true) (hold : Read source P old)
    (hw : Write source P new target) (hlocal : Value.SharedTransform D Δ Γ old new)
    (hr : Read source Q (.cyclicResLoan vis k Α_c b₀ b f ts inner)) (hn : ¬ P <+: Q) :
    ∃ inner', Read target Q (.cyclicResLoan vis k Α_c b₀ b f ts inner') ∧
      Value.SharedTransform D Δ Γ inner inner' := by
  have he := returnValueEnv_write hw
  obtain ⟨inner', hr', hp⟩ := he.cyclicResLoanTarget_outside hD (returnValueEnv_bindings hs)
    (returnValueEnv_read hold) hlocal
    (he.return_targetRoot_wf (returnValueEnv_bindings ht)) (returnValueEnv_read hr) (fun h => hn h.2)
  exact ⟨inner', returnValueEnv_read_inv hr', hp⟩

private theorem Read.crb_not_prefix {source v : Value} {P Q : PathElems}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    (hb : Read source P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)) (hr : Read source Q v)
    (hne : v ≠ .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) : ¬ P <+: Q := by
  intro hp
  have he := (returnValueEnv_read hb).leaf_prefix_eq (returnValueEnv_read hr) ⟨rfl, hp⟩
    (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  exact hne he.2

private theorem EnvWrite.returned_read {Ω Ω' : Env} {π : Path} {vis : Bool} {β : Option Lifetime}
    {returned v : Value} {Q : PathElems}
    (hw : EnvWrite Ω π (if vis then .fakeMutLoan β returned else returned) Ω')
    (hr : Read returned Q v) : ∃ π', EnvRead Ω' π' v := by
  cases vis with
  | false => exact ⟨π ++ Q, hw.read_written.append hr⟩
  | true => exact ⟨π ++ (.loan :: Q), hw.read_written.append (.fakeMutLoan rfl rfl hr)⟩

section SharedTargets

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
  {Ω Ω' : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
  {β_b β'_l : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
  {current cut returned : Value} {P : PathElems}
  (hwf : Env.WellFormed D Δ Γ Ω true)
  (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
  (hborrow : Read current P (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
  (hcut : Write current P (.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b) []) cut)
  (hwCut : cut.WellFormed D Δ Γ ∅ true)
  (hlinks : SequenceLinks D Δ Γ Ω.loanSet cut returned)
  (hwrite : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l returned else returned) Ω')
  (hbindings : ∀ b ∈ Ω'.bindings, b.2.WellFormed D Δ Γ ∅ true)
  (hlocalCut : Value.SharedTransform D Δ Γ (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b)
    (.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b) []))
  (hlocalRoot : Value.SharedTransform D Δ Γ (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)
    (if vis then .fakeMutLoan β'_l returned else returned))

include hwf hloan hborrow hcut hwCut hlinks hwrite hbindings hlocalCut hlocalRoot in
private theorem return_sharedLoan_target
    {π : Path} {visible : Bool} {k : LoanId} {a : Option Lifetime} {inner : Value}
    (hr : EnvRead Ω π (.shrLoan visible k a inner)) (hu : UsableSharedLifetime Γ a) :
    ∃ π' visible' b inner', EnvRead Ω' π' (.shrLoan visible' k b inner') ∧
      BC.LftLe Γ a b ∧ Value.SharedTransform D Δ Γ inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    have hn := hborrow.crb_not_prefix hi (by intro he; cases he)
    have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hloan hwf.declsWf).2.2.2.1
    obtain ⟨innerCut, hcutRead, hcutShared⟩ := hcut.sharedLoanTarget_shared hwf.declsWf
      hwCurrent hwCut hborrow hlocalCut hi hn
    obtain ⟨R, visible', b, inner', ht, hbranch, hle, hsteps⟩ := hlinks.sharedLoanTargets.read hcutRead hu
    obtain ⟨Α_i, hwi⟩ := hcutShared.targetWf
    obtain ⟨π', hr'⟩ := hwrite.returned_read ht
    exact ⟨π', visible', b, inner', hr', hle,
      hcutShared.trans (hsteps.toSharedTransform hwf.declsWf hwi)⟩
  · obtain ⟨inner', hr', hs⟩ := hwrite.sharedLoanTarget_outside hwf.declsWf hwf.bindingsWf hloan
      hlocalRoot (fun hl hv => hwrite.return_targetRoot_wf hbindings hl hv hwf.declsWf) hr hp
    exact ⟨π, visible, a, inner', hr', .refl rfl, hs⟩

include hwf hloan hborrow hcut hwCut hlinks hwrite hbindings hlocalCut hlocalRoot in
private theorem return_cmb_target
    {π : Path} {k : LoanId} {a : Option Lifetime} {promise₀ promise currentType₀ currentType : BC.Value} {inner : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow k Α_c a promise₀ promise currentType₀ currentType inner)) :
    ∃ π' b promise'₀ promise' currentType'₀ currentType' inner',
      EnvRead Ω' π' (.cyclicMutBorrow k Α_c b promise'₀ promise' currentType'₀ currentType' inner') ∧
      Value.SharedTransform D Δ Γ inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    have hn := hborrow.crb_not_prefix hi (by intro he; cases he)
    have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hloan hwf.declsWf).2.2.2.1
    obtain ⟨innerCut, hcutRead, hcutShared⟩ := hcut.cmbTarget_shared hwf.declsWf
      hwCurrent hwCut hborrow hlocalCut hi hn
    obtain ⟨R, b, promise'₀, promise', currentType'₀, currentType', inner₁, ht, -, -⟩ :=
      hlinks.cyclicLinks.borrowTarget hcutRead
    obtain ⟨π', hr'⟩ := hwrite.returned_read ht
    refine ⟨π', b, promise'₀, promise', currentType'₀, currentType', inner₁, hr', ?_⟩
    -- TODO(exadt-w3): `SharedTransform inner inner₁` from `hcutShared` (to `innerCut`) and the
    -- content subtyping steps `ContentRel innerCut inner₁` (Subtype-CyclicMutableBorrow): the
    -- shared transform is not transported along content subtyping steps in general.
    exact (fun _ => sorry) hcutShared
  · obtain ⟨inner', hr', hs⟩ := hwrite.cyclicMutBorrowTarget_outside hwf.declsWf hwf.bindingsWf hloan
      hlocalRoot (fun hl hv => hwrite.return_targetRoot_wf hbindings hl hv hwf.declsWf) hr hp
    exact ⟨π, a, promise₀, promise, currentType₀, currentType, inner', hr', hs⟩

include hwf hloan hborrow hcut hwCut hlinks hwrite hbindings hlocalCut hlocalRoot in
private theorem return_crl_target (hdead : BC.LftDead Γ (some β₀))
    {π : Path} {visible : Bool} {k : LoanId} {a₀ a : Lifetime}
    {future : BC.Value} {suffix : List BC.Value} {inner : Value}
    (hr : EnvRead Ω π (.cyclicResLoan visible k Α_c a₀ a future suffix inner)) (hlive : BC.LftLive Γ a₀) :
    ∃ π' visible' b suffix' inner',
      EnvRead Ω' π' (.cyclicResLoan visible' k Α_c a₀ b future suffix' inner') ∧
      Value.SharedTransform D Δ Γ inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he; exact hdead.not_live hlive)
    have hn := hborrow.crb_not_prefix hi (by intro he; cases he)
    have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hloan hwf.declsWf).2.2.2.1
    obtain ⟨innerCut, hcutRead, hcutShared⟩ := hcut.crlTarget_shared hwf.declsWf
      hwCurrent hwCut hborrow hlocalCut hi hn
    obtain ⟨R, visible', b, suffix', inner₁, ht, -⟩ := hlinks.cyclicResLoanTarget hcutRead
    obtain ⟨π', hr'⟩ := hwrite.returned_read ht
    refine ⟨π', visible', b, suffix', inner₁, hr', ?_⟩
    -- TODO(exadt-w3): `SharedTransform inner inner₁` from `hcutShared` (to `innerCut`) and the
    -- content subtyping steps `ContentSteps innerCut inner₁` (Subtype-CyclicReservedLoan): the
    -- shared transform is not transported along content subtyping steps in general.
    exact (fun _ => sorry) hcutShared
  · obtain ⟨inner', hr', hs⟩ := hwrite.cyclicResLoanTarget_outside hwf.declsWf hwf.bindingsWf hloan
      hlocalRoot (fun hl hv => hwrite.return_targetRoot_wf hbindings hl hv hwf.declsWf) hr hp
    exact ⟨π, visible, a, suffix, inner', hr', hs⟩

end SharedTargets

private theorem sequence_return_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {source target : Value} {ts : List BC.Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ Γ Α true)
    (h : subtypedValSequence D Δ (.ext Γ) Α Λ source ts target) :
    target.WellFormed D Δ Γ Α true := by
  induction ts generalizing Λ source with
  | nil =>
      change source = target at h
      subst target
      exact hw
  | cons t ts ih =>
      obtain ⟨next, hs, ht, -, hrest⟩ := h
      exact ih (hw.subtype hD hs) hrest

private theorem sequence_return_views {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {source target : Value} {f : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ Γ Α true)
    (ht : HasType D Δ Γ Α source f) (hdecl : subtypeSequence D Δ (.ext Γ) Α f ts)
    (h : subtypedValSequence D Δ (.ext Γ) Α Λ source (f :: ts) target) :
    ∀ σ ∈ f :: ts, SharedSubtypeVT D Δ Γ .sharedStrict target σ := by
  intro σ hσ
  have hm := BC.ExtSubtypeMode.isShared_sharedStrict
  have hv₁ := SharedSubtypeVT.trans_hasType hm hD hw (Γs := Γ)
    Value.sharedHiddenConstraints_sharedStrict_hyp
    (hw.shared_toBC Γ hm hD Value.sharedHiddenConstraints_sharedStrict_hyp) ht
  have hv := SharedSubtypeVT.trans hm hD hw (Γs := Γ)
    Value.sharedHiddenConstraints_sharedStrict_hyp hv₁
    (BC.ExtSubtype.regular_to_shared hm (hdecl.mem_subtype hσ))
  exact h.subtypeSteps.sharedSubtype hD hm ⟨Α, hw⟩ hv

theorem Env.returnReserved_sbToSl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b β'_l : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current cut v_p v_f : Value} {P : PathElems}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hborrow : Read current P (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hcut : Write current P (.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b) []) cut)
    (hwCut : cut.WellFormed D Δ Γ ∅ true)
    (hseqP : subtypedValSequence D Δ (.ext Γ) ∅ Ω.loanSet cut (p :: ts_b) v_p)
    (hseqF : subtypedValSequence D Δ (.ext Γ) (Ω.alphaAt Γ π_l) Ω.loanSet v_p (f_l :: ts_l) v_f)
    (htypeF : HasType D Δ Γ ∅ v_p f_l)
    (htoF : v_f.toBC = latestFuture f_l ts_l)
    (hwF : v_f.WellFormed D Δ Γ (Ω.alphaAt Γ π_l) true)
    (hdead : BC.LftDead Γ (some β₀))
    (hwrite : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω')
    (hbindings : ∀ b ∈ Ω'.bindings, b.2.WellFormed D Δ Γ ∅ true)
    (hnosb : Ω.NoHardShrBorrow Γ) :
    ∀ {π_b k a₀ initial b t},
      EnvRead Ω' π_b (.shrBorrow k a₀ initial b t) →
      ∃ π_l' visible β loan,
        EnvRead Ω' π_l' (.shrLoan visible k β loan) ∧ BC.LftLe Γ (some a₀) β ∧
        SharedSubtypeVT.UpToSat D Δ Γ (.sharedExists (some a₀)) loan initial := by
  have hD := hwf.declsWf
  have hwLoan := Env.wellFormed_read_at hwf.bindingsWf hloan hwf.declsWf
  have hwBorrow := hwLoan.2.2.2.1.read_at hborrow
  have hlocalCut := Value.SharedTransform.cut_cyclicResBorrow hD hwBorrow hdead
  have hwP := sequence_return_wf hD hwCut hseqP
  have hviews : ∀ σ ∈ f_l :: ts_l, SharedSubtypeVT D Δ Γ .sharedStrict v_f σ :=
    sequence_return_views hD hwP.of_empty_alpha
      (htypeF.mono_alpha (Finset.empty_subset _)) hwLoan.2.2.1 hseqF
  have hlocalRoot := Value.SharedTransform.return_cyclicResLoan (β'_l := β'_l) hD hwLoan hwF htoF hviews
  have hlinksP := subtypedValSequence.links hD hwCut hseqP
  have hlinksF := subtypedValSequence.links hD hwP.of_empty_alpha hseqF
  have hlinks := hlinksP.compose hlinksF
  intro π_b k a₀ initial b t hr
  exact Env.sbToSl_of_live_targets
    (return_sharedLoan_target hwf hloan hborrow hcut hwCut hlinks hwrite hbindings hlocalCut hlocalRoot)
    (Env.cyclicResBorrow_return_sharedBorrow_origin hloan hcut hlinksP hlinksF hwrite)
    hwf (fun hs _ => hnosb hs) hr

end BorrowCheck.LLBCA

end

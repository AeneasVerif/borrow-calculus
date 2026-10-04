module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivate
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturnShared
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

@[expose] public section

namespace BorrowCheck.LLBCA

open private ReturnObservation ReturnObservation.At Value.returnObservations
  Value.returnObservations_read SubtypeSteps.returnObservations EnvWrite.returnObservation_origin
  ReturnObservation.symbolic_at ReturnObservation.conditional_at ReturnObservation.Known
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

theorem Value.GuardsKnown.activationMutLoan {vis : Bool} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {τ : BC.Value} {τs : List BC.Value} :
    Value.GuardsKnown S (Value.activationMutLoan vis ℓ β₀ β τ τs) := by
  unfold Value.activationMutLoan Value.reservedFutureView
  split
  · exact Value.GuardsKnown.mutLoan.fakeMutLoan
  · exact Value.GuardsKnown.mutLoan

private theorem SharedSubtypeVT.activate_loan_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Α : BC.LftSet} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
    {current target v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).WellFormed D Δ Γ₀ S Α true)
    (hn : target.WellFormed D Δ Γ₀ S Α true)
    (hto : target.toBC = (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).toBC)
    (hdead : BC.LftDead Γ₀ (some α₀))
    (hviews : ∀ {Γ' b t}, BC.Ctx.Le Γ₀ Γ' → BC.LftLe Γ' (some β₀) b →
      t ∈ f :: ts → SharedSubtypeVT D Δ Γ' S target (.mutLoan b t))
    (hguard : Value.GuardsKnown S target)
    (h : SharedSubtypeVT D Δ Γ S v τ) :
    v = .resLoan res ℓ α₀ α p current vis β₀ β f ts → BC.Ctx.Le Γ₀ Γ →
      SharedSubtypeVT D Δ Γ S target τ := by
  have hc : BC.Compat D target.toBC
      (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).toBC := .refl hto
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv =>
      intro he hΓ
      cases hv
      cases he
  | ifThenElseKnownElim hv =>
      intro he hΓ
      cases hv
      cases he
  | ifThenElseKnownIntroTrue ht hg hi hcmp hw' ih =>
      intro he hΓ
      exact .ifThenElseKnownIntroTrue ht hg (ih hw hn @hviews hguard he hΓ) hcmp hw'
  | ifThenElseKnownIntroFalse ht hg hi hcmp hw' ih =>
      intro he hΓ
      exact .ifThenElseKnownIntroFalse ht hg (ih hw hn @hviews hguard he hΓ) hcmp hw'
  | resLoan hv hα hβ hpc hcur hm hs hwt =>
      intro he hΓ
      cases hv
      cases he
      have hwc := hw.2.2.2.1
      have hcurC : BC.Compat D current.toBC _ := hcur.toCompat hD hwc
      have hpcur : BC.Compat D p current.toBC := hw.2.2.2.2.1.symm
      have hpview : BC.Compat D p _ :=
        hw.2.2.2.2.2.1.trans ((hw.2.2.2.2.2.2.1.mem_subtype hm).toCompat hD hw.2.2.2.2.2.2.2.2.2.2.1)
      have hpc' := hpc.symm.trans (hpcur.trans hcurC)
      have hd := BC.LftDead.leDead (hΓ.lftDead hdead) hα
      exact SharedSubtypeVT.trans_resolved hD hn hguard
        (.resLoanDeadRight rfl hd hpc' (hcurC.symm.trans (hpcur.symm.trans hpview)) (hviews hΓ hβ hm))
        hs hwt
  | mutLoanRight ht hs ih =>
      intro he hΓ
      exact .mutLoanRight ht (ih hw hn @hviews hguard he (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | shrLoanRight ht hs ih =>
      intro he hΓ
      exact .shrLoanRight ht (ih hw hn @hviews hguard he hΓ)
  | mutBorrowDeadRight ht hd hcomp =>
      intro he hΓ
      cases he
      exact .mutBorrowDeadRight ht hd (hc.trans hcomp)
  | shrBorrowDeadRight ht hd hcomp =>
      intro he hΓ
      cases he
      exact .shrBorrowDeadRight ht hd (hc.trans hcomp)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro he hΓ
      exact .resLoanDeadRight ht hd hpc hcf (ih hw hn @hviews hguard he hΓ)
  | resBorrowDeadRight ht hs ih =>
      intro he hΓ
      exact .resBorrowDeadRight ht (ih hw hn @hviews hguard he hΓ)
  | bot ht hcomp =>
      intro he hΓ
      cases he
      exact .bot ht (hc.trans hcomp)
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv
  | deadShrBorrowSkip hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resBorrow hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResLoanSkip hv | cyclicResLoan hv | shrLoan hv
  | box hv | botBot hv | botEnter hv | adt hv | cons hv | shrLoanLeft hv =>
      intro he hΓ
      cases hv
      cases he

theorem Value.SharedTransform.activate_resLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
    {current target : Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).WellFormed D Δ Γ S Α true)
    (hn : target.WellFormed D Δ Γ S Α true)
    (hto : target.toBC = (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).toBC)
    (hdead : BC.LftDead Γ (some α₀))
    (hviews : ∀ {Γ' b t}, BC.Ctx.Le Γ Γ' → BC.LftLe Γ' (some β₀) b →
      t ∈ f :: ts → SharedSubtypeVT D Δ Γ' S target (.mutLoan b t))
    (hguard : Value.GuardsKnown S target) :
    Value.SharedTransform D Δ Γ S (.resLoan res ℓ α₀ α p current vis β₀ β f ts) target := by
  refine {
    sourceWf := ⟨Α, hw⟩
    targetWf := ⟨Α, hn⟩
    shape := congrArg BC.Value.shape hto
    sharedView := fun hΓ hs => hs.activate_loan_view hD hw hn hto hdead @hviews hguard rfl hΓ
    placeDeref := ?_ }
  intro Ω π π_out Q δ out hδ hp
  cases hp with
  | ifThenElse hv => cases hv
  | base hQ ho =>
      cases ho
      exact ⟨target, π, .base hQ rfl,
        fun _ => ⟨⟨Α, hn⟩, fun hs => hs.activate_loan_view hD hw hn hto hdead @hviews hguard rfl (.refl Γ)⟩⟩
  | enterReservedLoan hv hcap hi =>
      cases hv
      rcases hcap with he | he | he | ⟨γ, he, hle⟩
      · cases he
      · cases he
      · cases he
      · cases he
        exact ((hdead.leDead hle).not_live hδ).elim
  | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
  | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv | enterVirtualMutLoan hv
  | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
  | cyclicResBorrow hv | enterActivatedResLoan hv | enterActivatedResBorrow hv => cases hv

private theorem Value.activate_resBorrow_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {res_b : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
    {inner : Value} (hD : D.WellFormed)
    (hn : (if res_b then Value.activatedResBorrow (some α) (latestFuture p ts) β f inner
      else inner).WellFormed D Δ Γ S Α true)
    (hv : SharedSubtypeVT D Δ Γ S inner (.mutBorrow (some β₀) f (latestFuture p ts))) :
    BC.Compat D
      (if res_b then Value.activatedResBorrow (some α) (latestFuture p ts) β f inner else inner).toBC
      (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f).toBC := by
  cases res_b with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC]
      exact (hv.toCompat hD hn).trans (.mutBorrow rfl rfl (.refl rfl) (.refl rfl))
  | true => exact .refl (by simp only [↓reduceIte, Value.toBC])

private theorem SharedSubtypeVT.activate_borrow_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Α : BC.LftSet} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {inner v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hn : (if res_b then Value.activatedResBorrow (some α) (latestFuture p ts) β f inner
      else inner).WellFormed D Δ Γ₀ S Α true)
    (hviews : ∀ {Γ' b t f'}, BC.Ctx.Le Γ₀ Γ' → BC.LftGe Γ' (some β₀) b →
      t ∈ p :: ts → BC.Compat D f f' → SharedSubtypeVT D Δ Γ' S inner (.mutBorrow b f' t))
    (hguard : Value.GuardsKnown S
      (if res_b then Value.activatedResBorrow (some α) (latestFuture p ts) β f inner else inner))
    (h : SharedSubtypeVT D Δ Γ S v τ) :
    v = .resBorrow res_b ℓ α₀ α p ts β₀ β f → BC.Ctx.Le Γ₀ Γ →
      SharedSubtypeVT D Δ Γ S
        (if res_b then .activatedResBorrow (some α) (latestFuture p ts) β f inner else inner) τ := by
  have hc := Value.activate_resBorrow_compat (ℓ := ℓ) (α₀ := α₀) hD hn
    (hviews (.refl Γ₀) (.refl rfl) (latestFuture_mem p ts) (.refl rfl))
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv =>
      intro he hΓ
      cases hv
      cases he
  | ifThenElseKnownElim hv =>
      intro he hΓ
      cases hv
      cases he
  | ifThenElseKnownIntroTrue ht hg hi hcmp hw' ih =>
      intro he hΓ
      exact .ifThenElseKnownIntroTrue ht hg (ih hn @hviews hguard he hΓ) hcmp hw'
  | ifThenElseKnownIntroFalse ht hg hi hcmp hw' ih =>
      intro he hΓ
      exact .ifThenElseKnownIntroFalse ht hg (ih hn @hviews hguard he hΓ) hcmp hw'
  | resBorrow hv hα hβ hm hcf hs hwt =>
      intro he hΓ
      cases hv
      cases he
      apply SharedSubtypeVT.trans_resolved hD hn hguard ?_ hs hwt
      cases res_b with
      | false => exact .resBorrowDeadRight rfl (hviews hΓ hβ hm hcf)
      | true => exact .activatedResBorrow rfl rfl (hviews hΓ hβ hm hcf)
  | mutLoanRight ht hs ih =>
      intro he hΓ
      exact .mutLoanRight ht (ih hn @hviews hguard he (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | shrLoanRight ht hs ih =>
      intro he hΓ
      exact .shrLoanRight ht (ih hn @hviews hguard he hΓ)
  | mutBorrowDeadRight ht hd hcomp =>
      intro he hΓ
      cases he
      exact .mutBorrowDeadRight ht hd (hc.trans hcomp)
  | shrBorrowDeadRight ht hd hcomp =>
      intro he hΓ
      cases he
      exact .shrBorrowDeadRight ht hd (hc.trans hcomp)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro he hΓ
      exact .resLoanDeadRight ht hd hpc hcf (ih hn @hviews hguard he hΓ)
  | resBorrowDeadRight ht hs ih =>
      intro he hΓ
      exact .resBorrowDeadRight ht (ih hn @hviews hguard he hΓ)
  | bot ht hcomp =>
      intro he hΓ
      cases he
      exact .bot ht (hc.trans hcomp)
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv
  | deadShrBorrowSkip hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resLoan hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResLoanSkip hv | cyclicResLoan hv | shrLoan hv
  | box hv | botBot hv | botEnter hv | adt hv | cons hv | shrLoanLeft hv =>
      intro he hΓ
      cases hv
      cases he

theorem Value.SharedTransform.activate_resBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {inner : Value}
    (hD : D.WellFormed)
    (hw : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f).WellFormed D Δ Γ S Α true)
    (hn : (if res_b then Value.activatedResBorrow (some α) (latestFuture p ts) β f inner
      else inner).WellFormed D Δ Γ S Α true)
    (hviews : ∀ {Γ' b t f'}, BC.Ctx.Le Γ Γ' → BC.LftGe Γ' (some β₀) b →
      t ∈ p :: ts → BC.Compat D f f' → SharedSubtypeVT D Δ Γ' S inner (.mutBorrow b f' t))
    (hguardInner : Value.GuardsKnown S inner) :
    Value.SharedTransform D Δ Γ S (.resBorrow res_b ℓ α₀ α p ts β₀ β f)
      (if res_b then .activatedResBorrow (some α) (latestFuture p ts) β f inner else inner) := by
  have hguard : Value.GuardsKnown S
      (if res_b then Value.activatedResBorrow (some α) (latestFuture p ts) β f inner else inner) := by
    cases res_b with
    | false => exact hguardInner
    | true => exact hguardInner.activatedResBorrow
  refine {
    sourceWf := ⟨Α, hw⟩
    targetWf := ⟨Α, hn⟩
    shape := (Value.activate_resBorrow_compat (ℓ := ℓ) (α₀ := α₀) hD hn
      (hviews (.refl Γ) (.refl rfl) (latestFuture_mem p ts) (.refl rfl))).toShape
    sharedView := fun hΓ hs => hs.activate_borrow_view hD hn @hviews hguard rfl hΓ
    placeDeref := ?_ }
  intro Ω π π_out Q δ out hδ hp
  cases hp with
  | ifThenElse hv => cases hv
  | base hQ ho =>
      cases ho
      exact ⟨_, π, .base hQ rfl,
        fun _ => ⟨⟨Α, hn⟩, fun hs => hs.activate_borrow_view hD hn @hviews hguard rfl (.refl Γ)⟩⟩
  | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
  | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv | enterVirtualMutLoan hv
  | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
  | enterReservedLoan hv | cyclicResBorrow hv | enterActivatedResLoan hv | enterActivatedResBorrow hv => cases hv

private theorem EnvRead.activation_rb_not_prefix {Ω : Env} {π_b π : Path} {v : Value}
    {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
    (hb : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α p ts β₀ β f))
    (hr : EnvRead Ω π v) (hne : v ≠ .resBorrow res_b ℓ α₀ α p ts β₀ β f) :
    ¬ Path.IsPrefix π_b π := by
  intro hp
  exact hne (hb.leaf_prefix_eq hr hp (by
    intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2

section Disjoint

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
  {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
  {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b : BC.Value} {ts_l ts_b : List BC.Value}
  {current returned : Value}
  (hwf : Env.WellFormed D Δ Γ S Ω true)
  (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
  (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b))
  (hdisj : Path.Disjoint π_l π_b)
  (hlinks : SequenceLinks D Δ Γ S Ω.loanSet current returned)
  (hwLoan : EnvWrite Ω π_l
    (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
  (hwBorrow : EnvWrite Ω₁ π_b
    (if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b returned)
    else .mutBorrow ℓ β₀ β_b f_b returned) Ω₂)
  (hbindings₁ : ∀ b ∈ Ω₁.bindings, b.2.WellFormed D Δ Γ S ∅ true)
  (hbindings₂ : ∀ b ∈ Ω₂.bindings, b.2.WellFormed D Δ Γ S ∅ true)
  (hlocalLoan : Value.SharedTransform D Δ Γ S
    (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
    (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l))
  (hlocalBorrow : Value.SharedTransform D Δ Γ S
    (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b)
    (if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b returned)
    else .mutBorrow ℓ β₀ β_b f_b returned))

include hwf hloan hborrow hdisj hlinks hwLoan hwBorrow hbindings₁ hbindings₂ hlocalLoan hlocalBorrow in
private theorem activation_sharedLoan_target
    {π : Path} {visible : Bool} {k : LoanId} {a : Option Lifetime} {inner : Value}
    (hr : EnvRead Ω π (.shrLoan visible k a inner)) (hu : UsableSharedLifetime Γ a) :
    ∃ π' visible' b inner', EnvRead Ω₂ π' (.shrLoan visible' k b inner') ∧
      BC.LftLe Γ a b ∧ Value.SharedTransform D Δ Γ S inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    obtain ⟨R, visible', b, inner', ht, hbranch, hle, hsteps⟩ := hlinks.sharedLoanTargets.read hi hu
    obtain ⟨Α, hwi⟩ := hwf.wellFormed_read (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
    exact ⟨π_b ++ (if res_b then .loan :: .deref :: R else .deref :: R), visible', b, inner',
      Env.activateReserved_returned_read hwBorrow ht,
      hle, hsteps.toSharedTransform hwf.declsWf hwi
        (hwf.guardsKnown (hr.append (.shrLoan rfl rfl (.base rfl rfl))))⟩
  · obtain ⟨middle, hm, hrel₀⟩ := hwLoan.sharedLoanTarget_outside hwf.declsWf hwf.bindingsWf
      hloan hlocalLoan (hwLoan.return_targetRoot_wf hbindings₁) hr hp
    have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hn := hb₁.activation_rb_not_prefix hm (by intro he; cases he)
    obtain ⟨last, ht, hrel⟩ := hwBorrow.sharedLoanTarget_outside hwf.declsWf hbindings₁
      hb₁ hlocalBorrow (hwBorrow.return_targetRoot_wf hbindings₂) hm hn
    exact ⟨π, visible, a, last, ht, .refl rfl, hrel₀.trans hrel⟩

include hwf hloan hborrow hdisj hlinks hwLoan hwBorrow hbindings₁ hbindings₂ hlocalLoan hlocalBorrow in
private theorem activation_cmb_target
    {π : Path} {k : LoanId} {a : Option Lifetime} {promise stored : BC.Value} {inner : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow k a promise stored inner)) :
    ∃ π' b promise' stored' inner', EnvRead Ω₂ π' (.cyclicMutBorrow k b promise' stored' inner') ∧
      Value.SharedTransform D Δ Γ S inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    obtain ⟨R, b, promise', stored', ht, htrace⟩ := hlinks.cyclicLinks.borrowTarget hi
    obtain ⟨Α, hwi⟩ := hwf.wellFormed_read (hr.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
    exact ⟨π_b ++ (if res_b then .loan :: .deref :: R else .deref :: R), b, promise', stored', inner,
      Env.activateReserved_returned_read hwBorrow ht,
      .refl hwi⟩
  · obtain ⟨middle, hm, hrel₀⟩ := hwLoan.cyclicMutBorrowTarget_outside hwf.declsWf hwf.bindingsWf
      hloan hlocalLoan (hwLoan.return_targetRoot_wf hbindings₁) hr hp
    have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hn := hb₁.activation_rb_not_prefix hm (by intro he; cases he)
    obtain ⟨last, ht, hrel⟩ := hwBorrow.cyclicMutBorrowTarget_outside hwf.declsWf hbindings₁
      hb₁ hlocalBorrow (hwBorrow.return_targetRoot_wf hbindings₂) hm hn
    exact ⟨π, a, promise, stored, last, ht, hrel₀.trans hrel⟩

include hwf hloan hborrow hdisj hlinks hwLoan hwBorrow hbindings₁ hbindings₂ hlocalLoan hlocalBorrow in
private theorem activation_crl_target
    {π : Path} {visible : Bool} {k : LoanId} {a₀ a : Lifetime}
    {future : BC.Value} {suffix : List BC.Value} {inner : Value}
    (hr : EnvRead Ω π (.cyclicResLoan visible k a₀ a future suffix inner)) :
    ∃ π' visible' b suffix' inner', EnvRead Ω₂ π' (.cyclicResLoan visible' k a₀ b future suffix' inner') ∧
      Value.SharedTransform D Δ Γ S inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    obtain ⟨R, visible', b, suffix', ht⟩ := hlinks.cyclicResLoanTarget hi
    obtain ⟨Α, hwi⟩ := hwf.wellFormed_read (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
    exact ⟨π_b ++ (if res_b then .loan :: .deref :: R else .deref :: R), visible', b, suffix', inner,
      Env.activateReserved_returned_read hwBorrow ht,
      .refl hwi⟩
  · obtain ⟨middle, hm, hrel₀⟩ := hwLoan.cyclicResLoanTarget_outside hwf.declsWf hwf.bindingsWf
      hloan hlocalLoan (hwLoan.return_targetRoot_wf hbindings₁) hr hp
    have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hn := hb₁.activation_rb_not_prefix hm (by intro he; cases he)
    obtain ⟨last, ht, hrel⟩ := hwBorrow.cyclicResLoanTarget_outside hwf.declsWf hbindings₁
      hb₁ hlocalBorrow (hwBorrow.return_targetRoot_wf hbindings₂) hm hn
    exact ⟨π, visible, a, suffix, last, ht, hrel₀.trans hrel⟩

include hloan hlinks hwLoan hwBorrow in
private theorem activation_sharedBorrow_origin
    {π : Path} {k : LoanId} {Q : Projs} {a₀ : Lifetime}
    {initial t : BC.Value} {b : Option Lifetime}
    (hr : EnvRead Ω₂ π (.shrBorrow k Q a₀ initial b t)) :
    ∃ π₀ a t₀, EnvRead Ω π₀ (.shrBorrow k Q a₀ initial a t₀) := by
  rcases hwBorrow.read_cases hr with ⟨hd, hs⟩ | ⟨P, hπ, hs⟩ |
    ⟨P, hπ, hn, old, hs, hw⟩
  · rcases hwLoan.read_cases hs with ⟨hd, ho⟩ | ⟨P, hπ, ho⟩ |
      ⟨P, hπ, hn, old, ho, hw⟩
    · exact ⟨π, b, t, ho⟩
    · obtain ⟨R, hP, hi⟩ := Read.reservedLoanActivation_payload
        (inner := .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l)
        ho (by intro he; cases he) (by intro he; cases he)
      cases hi with
      | ifThenElse hv => cases hv
      | base hp hv => cases hv
      | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | bot hv | fieldTuple hv | fieldAdt hv => cases hv
    · exact (hw.shrBorrow_not_ancestor hn).elim
  · have hinner : ∃ R, Read (.mutBorrow ℓ β₀ β_b f_b returned) R
        (.shrBorrow k Q a₀ initial b t) := by
      cases res_b with
      | false => exact ⟨P, hs⟩
      | true =>
          rcases hs.single_child (Value.single_child_of_equations (e := .loan)
              (inner := .mutBorrow ℓ β₀ β_b f_b returned)
              (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
            ⟨he, hv⟩ | ⟨R, he, hi⟩
          · cases hv
          · exact ⟨R, hi⟩
    obtain ⟨R, hi⟩ := hinner
    rcases hi.single_child (Value.single_child_of_equations (e := .deref) (inner := returned)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨he, hv⟩ | ⟨S, he, hr⟩
    · cases hv
    · obtain ⟨S₀, a, t₀, ho, ht, hle, hsub⟩ := hlinks.sharedBorrowOrigins.read hr
      exact ⟨π_l ++ (.loan :: S₀), a, t₀, hloan.append (.resLoan rfl rfl ho)⟩
  · exact (hw.shrBorrow_not_ancestor hn).elim

include hwf hloan hborrow hdisj hlinks hwLoan hwBorrow hbindings₁ hbindings₂ hlocalLoan hlocalBorrow in
theorem Env.activateReserved_sbToSl (hnosb : Ω.NoHardShrBorrow Γ) :
    ∀ {π_b' k Q a₀ initial b t},
      EnvRead Ω₂ π_b' (.shrBorrow k Q a₀ initial b t) →
      ∃ π_l' π' visible β loan value,
        EnvRead Ω₂ π_l' (.shrLoan visible k β loan) ∧ BC.LftLe Γ (some a₀) β ∧
        PlaceEval Γ Ω₂ (π_l' ++ [PathElem.loan]) loan Q (.deref a₀) value π' ∧
        SharedSubtypeVT D Δ Γ S value initial := by
  apply Env.sbToSl_of_live_targets
    (activation_sharedLoan_target hwf hloan hborrow hdisj hlinks hwLoan hwBorrow
      hbindings₁ hbindings₂ hlocalLoan hlocalBorrow)
    (activation_cmb_target hwf hloan hborrow hdisj hlinks hwLoan hwBorrow
      hbindings₁ hbindings₂ hlocalLoan hlocalBorrow)
    (fun hr _ => activation_crl_target hwf hloan hborrow hdisj hlinks hwLoan hwBorrow
      hbindings₁ hbindings₂ hlocalLoan hlocalBorrow hr)
    (activation_sharedBorrow_origin hloan hlinks hwLoan hwBorrow) hwf
  intro π π' k Q a₀ initial a a' t t' hs ht
  exact hnosb hs

include hwf hloan hborrow hdisj hlinks hwLoan hwBorrow hbindings₁ hbindings₂ in
theorem Env.activateReserved_wellFormed
    (hdead : BC.LftDead Γ (some α₀))
    (hcurrent : HasType D Δ Γ ∅ current p_b)
    (hfuture : BC.Subtype D Δ.toBC Γ ∅ f_b f_l)
    (hseq : subtypedValSequence D Δ Γ ∅ Ω.loanSet S current (p_b :: ts_b) returned)
    (hwReturned : returned.WellFormed D Δ Γ S ∅ true)
    (hto : returned.toBC = latestFuture p_b ts_b)
    (hnosb : Ω.NoHardShrBorrow Γ) : Env.WellFormed D Δ Γ S Ω₂ true := by
  have hD := hwf.declsWf
  have hwL := Env.wellFormed_read_at hwf.bindingsWf hloan
  have hwB := Env.wellFormed_read_at hwf.bindingsWf hborrow
  have hwCurrent := hwL.2.2.2.1
  have hnL := Value.resLoan_activated_wf hwL hdead
  have hnB := Value.resBorrow_activated_wf hwB hwReturned hto
  have hloanImage :
      (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l).toBC =
        (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC := by
    cases res with
    | false =>
        cases vis with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationMutLoan_toBC]
        | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationMutLoan_toBC]
    | true => simp only [↓reduceIte, Value.toBC]
  have hfutureWf : ∀ t ∈ f_l :: ts_l, BC.Value.WellFormed D Δ.toBC t := by
    intro t hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hwL.2.2.2.2.2.2.2.2.2.2.1
    · exact hwL.2.2.2.2.2.2.2.2.2.2.2 t hm
  have hloanViews : ∀ {Γ' b t}, BC.Ctx.Le Γ Γ' → BC.LftLe Γ' (some β₀) b →
      t ∈ f_l :: ts_l →
      SharedSubtypeVT D Δ Γ' S
        (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
          (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) (.mutLoan b t) := by
    intro Γ' b t hΓ hle hm
    cases res with
    | false => exact .activationMutLoan hle hm (BC.Value.WellFormed.mutLoan_iff.mpr (hfutureWf t hm))
    | true =>
        exact .activatedResLoanSkip rfl
          (.activationMutLoan hle hm (BC.Value.WellFormed.mutLoan_iff.mpr (hfutureWf t hm)))
  have hguardLoan : Value.GuardsKnown S
      (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l) := by
    cases res with
    | false => exact Value.GuardsKnown.activationMutLoan
    | true => exact Value.GuardsKnown.activationMutLoan.activatedResLoan
  have hlocalLoan := Value.SharedTransform.activate_resLoan hD hwL hnL hloanImage hdead @hloanViews
    hguardLoan
  have hreturnedViews : ∀ t ∈ p_b :: ts_b, SharedSubtypeVT D Δ Γ S returned t := by
    intro t hm
    have ht := BC.Subtype.trans hcurrent (hwB.2.2.2.2.1.mem_subtype hm)
    have hv := SharedSubtypeVT.trans hD hwCurrent (hwCurrent.shared_toBC hD)
      (ht.toShared hD hwCurrent.toBC)
    exact hseq.subtypeSteps.sharedSubtype hD ⟨∅, hwCurrent⟩
      (Value.GuardsKnown.child (e := .loan) (hwf.guardsKnown hloan) rfl) hv
  have hborrowViews : ∀ {Γ' b t f'}, BC.Ctx.Le Γ Γ' → BC.LftGe Γ' (some β₀) b →
      t ∈ p_b :: ts_b → BC.Compat D f_b f' →
      SharedSubtypeVT D Δ Γ' S (.mutBorrow ℓ β₀ β_b f_b returned) (.mutBorrow b f' t) := by
    intro Γ' b t f' hΓ hge hm hc
    exact .mutBorrow rfl rfl hge hc ((hreturnedViews t hm).mono hΓ)
  have hguardCurrent : Value.GuardsKnown S current := fun hread => by
    simp only [SymbolFacts.guard,
      hwf.guardFacts ((hloan.append (.resLoan rfl rfl (.base rfl rfl))).append hread)]
  have hguardReturned : Value.GuardsKnown S (.mutBorrow ℓ β₀ β_b f_b returned) :=
    Value.GuardsKnown.mutBorrow (hseq.subtypeSteps.guardsKnown_return hguardCurrent)
  have hlocalBorrow := Value.SharedTransform.activate_resBorrow hD hwB hnB @hborrowViews
    hguardReturned
  have hreserved :=
    Env.activateReserved_reservedPairs hloan hborrow hdisj hlinks hto hwLoan hwBorrow hwf
  have hshared : current.SharedLoanUnique := by
    intro P Q visible visible' k a a' value value' hp hq
    have he := hwf.loanUnique (hloan.append (.resLoan rfl rfl hp))
      (hloan.append (.resLoan rfl rfl hq)) rfl rfl
    exact (List.cons.inj (List.append_cancel_left (congrArg Path.projs he))).2
  have hmidOrigin : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω₁ ρ v → a.At v →
      (∃ σ w, EnvRead Ω σ w ∧ a.At w) ∨ a.Known S := by
    apply EnvWrite.returnObservation_origin hwLoan (fun hr ha => .inl ⟨_, _, hr, ha⟩)
    intro a ha
    cases res with
    | false | true =>
        cases vis with
        | false | true =>
            cases β_l with
            | none | some β =>
                simp [Value.activationMutLoan, Value.reservedFutureView, Value.returnObservations] at ha
  have horigin : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω₂ ρ v → a.At v →
      (∃ σ w, EnvRead Ω σ w ∧ a.At w) ∨ a.Known S := by
    apply EnvWrite.returnObservation_origin hwBorrow hmidOrigin
    intro a ha
    have ha' : a ∈ returned.returnObservations := by
      cases res_b with
      | false =>
          simpa only [Bool.false_eq_true, if_false, Value.returnObservations] using ha
      | true => simpa only [if_true, Value.returnObservations] using ha
    rcases SubtypeSteps.returnObservations hseq.subtypeSteps a ha' with hc | hk
    · obtain ⟨P, w, hr, hm⟩ := Value.returnObservations_read hc
      exact .inl ⟨π_l ++ (.loan :: P), w, hloan.append (.resLoan rfl rfl hr), hm⟩
    · exact .inr hk
  have hsymOrigin {ρ s transparent lv}
      (hr : EnvRead Ω₂ ρ (.lit (some (s, transparent)) lv)) :
      ∃ ρ₀ transparent₀ lv₀,
        EnvRead Ω ρ₀ (.lit (some (s, transparent₀)) lv₀) ∧ lv₀.lit = lv.lit := by
    rcases horigin hr
      (show (ReturnObservation.symbolic s lv.lit).At
        (.lit (some (s, transparent)) lv) from ⟨rfl, rfl⟩) with ⟨ρ₀, w, hs, ha⟩ | hk
    · obtain ⟨transparent₀, lv₀, rfl, he⟩ := ReturnObservation.symbolic_at ha
      exact ⟨ρ₀, transparent₀, lv₀, hs, he.symm⟩
    · exact hk.elim
  have hguardFacts {ρ s b child other} (hr : EnvRead Ω₂ ρ (.ifThenElse s b child other)) :
      S.lookup s = some (.bool b) := by
    rcases horigin hr
      (show (ReturnObservation.conditional s b).At (.ifThenElse s b child other) from ⟨rfl, rfl⟩)
      with ⟨ρ₀, w, hs, ha⟩ | hk
    · obtain ⟨child₀, other₀, rfl⟩ := ReturnObservation.conditional_at ha
      exact hwf.guardFacts hs
    · exact SymbolFacts.lookup_of_guard hk
  have hsymbolFacts {ρ s transparent lv}
      (hr : EnvRead Ω₂ ρ (.lit (some (s, transparent)) lv)) : S.lookup s = some lv.lit := by
    obtain ⟨ρ₀, transparent₀, lv₀, hs, he⟩ := hsymOrigin hr
    rw [← he]
    exact hwf.symbolFacts hs
  exact {
    declsWf := hD
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hbindings₂
    symbolicAgreement := fun hr hr' => by
      obtain ⟨ρ, transparent, lv, hs, he⟩ := hsymOrigin hr
      obtain ⟨ρ', transparent', lv', hs', he'⟩ := hsymOrigin hr'
      exact he.symm.trans ((hwf.symbolicAgreement hs hs').trans he')
    symbolicConditionalAgreement := fun hr hr' =>
      Option.some.inj ((hsymbolFacts hr).symm.trans (hguardFacts hr'))
    conditionalAgreement := fun hr hr' => by
      have he := Option.some.inj ((hguardFacts hr).symm.trans (hguardFacts hr'))
      injection he
    symbolFacts := hsymbolFacts
    guardFacts := hguardFacts
    mlToMb := Env.activateReserved_mlToMb hloan hborrow hdisj hlinks hwLoan hwBorrow hwf hfuture
    mbToMl := Env.activateReserved_mbToMl hloan hborrow hdisj hlinks hwLoan hwBorrow hwf hfuture
    cmlToCmb := Env.activateReserved_cmlToCmb hloan hborrow hdisj hlinks hto hwLoan hwBorrow hwf
    cmbToCml := Env.activateReserved_cmbToCml hloan hborrow hdisj hlinks hto hwLoan hwBorrow hwf
    rlToRb := hreserved.rlToRb
    rbToRl := hreserved.rbToRl
    crlToCrb := hreserved.crlToCrb
    crbToCrl := hreserved.crbToCrl
    loanUnique := Env.activateReserved_loanUnique hloan hdisj hlinks hwLoan hwBorrow hwf
      (hseq.sharedLoanUnique hshared)
    borrowUnique := Env.activateReserved_borrowUnique hloan hborrow hdisj hlinks hwLoan hwBorrow hwf
    sbToSl := Env.activateReserved_sbToSl hwf hloan hborrow hdisj hlinks hwLoan hwBorrow
      hbindings₁ hbindings₂ hlocalLoan hlocalBorrow hnosb }

end Disjoint

end BorrowCheck.LLBCA

end

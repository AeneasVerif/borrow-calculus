module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturn

@[expose] public section

namespace BorrowCheck.LLBCA

local macro "gk_ne" : tactic => `(tactic| (intro s b u τ h; cases h))
local macro "gk_child" : tactic =>
  `(tactic| (intro e c hc; cases e with
    | deref | loan | bot | var | cycle | field _ | ifThenElse =>
        first
        | (simp [Value.childAt] at hc; done)
        | simpa [Value.childAt] using hc))
local macro "gk_leaf" : tactic =>
  `(tactic| (intro e c hc; cases e with
    | deref | loan | bot | var | cycle | field _ | ifThenElse =>
        simp [Value.childAt] at hc))

theorem Value.GuardsKnown.fakeMutLoan {α : Option Lifetime} {v : Value}
    (h : Value.GuardsKnown S v) : Value.GuardsKnown S (.fakeMutLoan α v) :=
  Value.GuardsKnown.of_child (by gk_ne) (by gk_child) h

theorem Value.GuardsKnown.mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ : BC.Value} {v : Value} (h : Value.GuardsKnown S v) :
    Value.GuardsKnown S (.mutBorrow ℓ α₀ α τ v) :=
  Value.GuardsKnown.of_child (by gk_ne) (by gk_child) h

theorem Value.GuardsKnown.activatedResBorrow {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    {v : Value} (h : Value.GuardsKnown S v) :
    Value.GuardsKnown S (.activatedResBorrow α τ_p β τ_f v) :=
  Value.GuardsKnown.of_child (by gk_ne) (by gk_child) h

theorem Value.GuardsKnown.activatedResLoan {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
    {v : Value} (h : Value.GuardsKnown S v) :
    Value.GuardsKnown S (.activatedResLoan α τ_p τ_c β τ_f v) :=
  Value.GuardsKnown.of_child (by gk_ne) (by gk_child) h

theorem Value.GuardsKnown.mutLoan {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
    {τ : BC.Value} {τs : List BC.Value} :
    Value.GuardsKnown S (.mutLoan vis ℓ β₀ β τ τs) :=
  Value.GuardsKnown.leaf (by gk_ne) (by gk_leaf)

theorem Value.GuardsKnown.deadMutBorrow_none {α : Option Lifetime} {τ_p τ_c : BC.Value} :
    Value.GuardsKnown S (.deadMutBorrow α τ_p τ_c none) :=
  Value.GuardsKnown.leaf (by gk_ne) (by gk_leaf)

private theorem SharedSubtypeVT.cut_crb_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Α : BC.LftSet} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {f p : BC.Value} {ts : List BC.Value} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ β₀ β f p ts).WellFormed D Δ Γ₀ S Α true)
    (hd : BC.LftDead Γ₀ (some β₀))
    (h : SharedSubtypeVT D Δ Γ S v τ) :
    v = .cyclicResBorrow ℓ β₀ β f p ts → BC.Ctx.Le Γ₀ Γ →
      SharedSubtypeVT D Δ Γ S (.deadMutBorrow none f (latestFuture p ts) none) τ := by
  have hcompat : BC.Compat D (Value.deadMutBorrow none f (latestFuture p ts) none).toBC
      (Value.cyclicResBorrow ℓ β₀ β f p ts).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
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
      exact .ifThenElseKnownIntroTrue ht hg (ih hw he hΓ) hcmp hw'
  | ifThenElseKnownIntroFalse ht hg hi hcmp hw' ih =>
      intro he hΓ
      exact .ifThenElseKnownIntroFalse ht hg (ih hw he hΓ) hcmp hw'
  | cyclicResBorrow hv ht hge hm hc hs hwt =>
      intro he hΓ
      cases hv
      cases he
      have hdead := BC.LftDead.leDead (hΓ.lftDead hd) hge
      have hcomp := (SharedSubtypeVT.cyclicResBorrow rfl ht hge hm hc hs hwt).toCompat hD hw
      rw [ht] at hcomp
      exact .mutBorrowDeadRight ht hdead (hcompat.trans hcomp)
  | mutLoanRight ht hs ih =>
      intro he hΓ
      exact .mutLoanRight ht (ih hw he (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | shrLoanRight ht hs ih =>
      intro he hΓ
      exact .shrLoanRight ht (ih hw he hΓ)
  | mutBorrowDeadRight ht hdead hc =>
      intro he hΓ
      cases he
      exact .mutBorrowDeadRight ht hdead (hcompat.trans hc)
  | shrBorrowDeadRight ht hdead hc =>
      intro he hΓ
      cases he
      exact .shrBorrowDeadRight ht hdead (hcompat.trans hc)
  | resLoanDeadRight ht hdead hpc hcf hs ih =>
      intro he hΓ
      exact .resLoanDeadRight ht hdead hpc hcf (ih hw he hΓ)
  | resBorrowDeadRight ht hs ih =>
      intro he hΓ
      exact .resBorrowDeadRight ht (ih hw he hΓ)
  | bot ht hc =>
      intro he hΓ
      cases he
      exact .bot ht (hcompat.trans hc)
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv
  | deadShrBorrowSkip hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resBorrow hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | cyclicResLoan hv
  | activatedResLoan hv | activatedResLoanSkip hv | shrLoan hv | box hv | botBot hv
  | botEnter hv | adt hv | cons hv | shrLoanLeft hv =>
      intro he hΓ
      cases hv
      cases he

theorem Value.SharedTransform.cut_cyclicResBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {f p : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResBorrow ℓ β₀ β f p ts).WellFormed D Δ Γ S Α true)
    (hd : BC.LftDead Γ (some β₀)) :
    Value.SharedTransform D Δ Γ S (.cyclicResBorrow ℓ β₀ β f p ts)
      (.deadMutBorrow none f (latestFuture p ts) none) := by
  have hn : (Value.deadMutBorrow none f (latestFuture p ts) none).WellFormed D Δ Γ S ∅ true :=
    ⟨hw.2.1, .empty, hw.2.2.2.1, BC.Value.WellFormed.latestFuture hw.2.2.2.2.1 hw.2.2.2.2.2⟩
  refine {
    sourceWf := ⟨Α, hw⟩
    targetWf := ⟨∅, hn⟩
    shape := by simp only [Value.toBC, BC.Value.shape]
    sharedView := fun hΓ hs => hs.cut_crb_view hD hw hd rfl hΓ
    placeDeref := ?_ }
  intro Ω π π_out Q δ out hδ hp
  cases hp with
  | ifThenElse hv => cases hv
  | base hQ ho =>
      cases ho
      exact ⟨_, π, .base hQ rfl,
        fun _ => ⟨⟨∅, hn⟩, fun hs => hs.cut_crb_view hD hw hd rfl (.refl Γ)⟩⟩
  | cyclicResBorrow hv hQ hcap hl hi =>
      cases hv
      rcases hcap with hm | hi | hn | ⟨γ, he, hle⟩
      · cases hm
      · cases hi
      · cases hn
      · cases he
        exact ((BC.LftDead.leDead hd hle).not_live hδ).elim
  | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
  | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv | enterVirtualMutLoan hv
  | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
  | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv => cases hv

private theorem SharedSubtypeVT.return_crl_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Α : BC.LftSet} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β'_l : Option Lifetime} {f : BC.Value} {ts : List BC.Value} {current returned v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResLoan vis ℓ β₀ β_l f ts current).WellFormed D Δ Γ₀ S Α true)
    (hwReturned : returned.WellFormed D Δ Γ₀ S Α true)
    (hto : returned.toBC = latestFuture f ts)
    (hviews : ∀ σ ∈ f :: ts, SharedSubtypeVT D Δ Γ₀ S returned σ)
    (hguard : Value.GuardsKnown S returned)
    (h : SharedSubtypeVT D Δ Γ S v τ) :
    v = .cyclicResLoan vis ℓ β₀ β_l f ts current → BC.Ctx.Le Γ₀ Γ →
      SharedSubtypeVT D Δ Γ S (if vis then .fakeMutLoan β'_l returned else returned) τ := by
  have hguardNew :
      Value.GuardsKnown S (if vis then Value.fakeMutLoan β'_l returned else returned) := by
    cases vis with
    | false => exact hguard
    | true => exact hguard.fakeMutLoan
  have hwNew : (if vis then Value.fakeMutLoan β'_l returned else returned).WellFormed D Δ Γ₀ S Α true := by
    cases vis with
    | false => exact hwReturned
    | true => exact hwReturned
  have hshape : (if vis then Value.fakeMutLoan β'_l returned else returned).toBC.shape =
      (Value.cyclicResLoan vis ℓ β₀ β_l f ts current).toBC.shape := by
    cases vis with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
    | true => simp only [↓reduceIte, Value.toBC, hto, BC.Value.shape]
  have hcompat : BC.Compat D
      (if vis then Value.fakeMutLoan β'_l returned else returned).toBC
      (Value.cyclicResLoan vis ℓ β₀ β_l f ts current).toBC :=
    BC.Compat.ofShape hwNew.toBC hw.toBC hshape
  have hbase : ∀ σ ∈ f :: ts,
      SharedSubtypeVT D Δ Γ₀ S (if vis then .fakeMutLoan β'_l returned else returned) σ := by
    intro σ hσ
    cases vis with
    | false => exact hviews σ hσ
    | true => exact .fakeMutLoanSkip rfl (hviews σ hσ)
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
      exact .ifThenElseKnownIntroTrue ht hg (ih hw hwReturned hviews hguard hguardNew hwNew hbase he hΓ) hcmp hw'
  | ifThenElseKnownIntroFalse ht hg hi hcmp hw' ih =>
      intro he hΓ
      exact .ifThenElseKnownIntroFalse ht hg (ih hw hwReturned hviews hguard hguardNew hwNew hbase he hΓ) hcmp hw'
  | cyclicResLoan hv hle hm hs hwt =>
      intro he hΓ
      cases hv
      cases he
      exact SharedSubtypeVT.trans_resolved hD hwNew hguardNew
        (.mutLoanRight rfl ((hbase _ hm).mono (hΓ.trans (BC.Ctx.Le.kill_self _ _)))) hs hwt
  | mutLoanRight ht hs ih =>
      intro he hΓ
      exact .mutLoanRight ht (ih hw hwReturned hviews hguard hguardNew hwNew hbase he (hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | shrLoanRight ht hs ih =>
      intro he hΓ
      exact .shrLoanRight ht (ih hw hwReturned hviews hguard hguardNew hwNew hbase he hΓ)
  | mutBorrowDeadRight ht hd hc =>
      intro he hΓ
      cases he
      exact .mutBorrowDeadRight ht hd (hcompat.trans hc)
  | shrBorrowDeadRight ht hd hc =>
      intro he hΓ
      cases he
      exact .shrBorrowDeadRight ht hd (hcompat.trans hc)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro he hΓ
      exact .resLoanDeadRight ht hd hpc hcf (ih hw hwReturned hviews hguard hguardNew hwNew hbase he hΓ)
  | resBorrowDeadRight ht hs ih =>
      intro he hΓ
      exact .resBorrowDeadRight ht (ih hw hwReturned hviews hguard hguardNew hwNew hbase he hΓ)
  | bot ht hc =>
      intro he hΓ
      cases he
      exact .bot ht (hcompat.trans hc)
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv
  | deadShrBorrowSkip hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resBorrow hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResLoanSkip hv | shrLoan hv | box hv | botBot hv
  | botEnter hv | adt hv | cons hv | shrLoanLeft hv =>
      intro he hΓ
      cases hv
      cases he

theorem Value.SharedTransform.return_cyclicResLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β'_l : Option Lifetime} {f : BC.Value} {ts : List BC.Value} {current returned : Value}
    (hD : D.WellFormed)
    (hw : (Value.cyclicResLoan vis ℓ β₀ β_l f ts current).WellFormed D Δ Γ S Α true)
    (hwReturned : returned.WellFormed D Δ Γ S Α true)
    (hto : returned.toBC = latestFuture f ts)
    (hviews : ∀ σ ∈ f :: ts, SharedSubtypeVT D Δ Γ S returned σ)
    (hguard : Value.GuardsKnown S returned) :
    Value.SharedTransform D Δ Γ S (.cyclicResLoan vis ℓ β₀ β_l f ts current)
      (if vis then .fakeMutLoan β'_l returned else returned) := by
  have hwNew : (if vis then Value.fakeMutLoan β'_l returned else returned).WellFormed D Δ Γ S Α true := by
    cases vis with
    | false => exact hwReturned
    | true => exact hwReturned
  refine {
    sourceWf := ⟨Α, hw⟩
    targetWf := ⟨Α, hwNew⟩
    shape := ?_
    sharedView := fun hΓ hs => hs.return_crl_view hD hw hwReturned hto hviews hguard rfl hΓ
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
            fun hs => hs.return_crl_view hD hw hwReturned hto hviews hguard rfl (.refl Γ)⟩⟩
    | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
    | enterDeadMutBorrow hv | enterDeadShrBorrow hv | enterSharedLoan hv | enterVirtualMutLoan hv
    | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv

private def returnValueEnv (v : Value) : Env := ⟨[.binding (.named "value") v]⟩

private theorem returnValueEnv_bindings {D Δ Γ v}
    (hw : v.WellFormed D Δ Γ S ∅ true) :
    ∀ b ∈ (returnValueEnv v).bindings, b.2.WellFormed D Δ Γ S ∅ true := by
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

theorem EnvWrite.return_targetRoot_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω')
    (hbindings : ∀ b ∈ Ω'.bindings, b.2.WellFormed D Δ Γ S ∅ true)
    {root target : Value} (hl : Ω.lookup π.pos = some root)
    (hv : Write root π.projs new target) : ∃ Α, target.WellFormed D Δ Γ S Α true := by
  have hw' : EnvWrite Ω π new (Ω.update π.pos target) := .base hl hv rfl
  have he := EnvWrite.det hw hw'
  have hr : EnvRead Ω' ⟨π.pos, []⟩ target := by
    rw [he]
    exact .base (Env.lookup_update_self hl) (.base rfl rfl)
  exact Env.wellFormed_read_of_bindings hbindings hr

theorem Write.sharedLoanTarget_shared {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target old new : Value} {P Q : PathElems}
    {vis : Bool} {k : LoanId} {a : Option Lifetime} {inner : Value}
    (hD : D.WellFormed) (hs : source.WellFormed D Δ Γ S ∅ true)
    (ht : target.WellFormed D Δ Γ S ∅ true) (hold : Read source P old)
    (hw : Write source P new target) (hlocal : Value.SharedTransform D Δ Γ S old new)
    (hr : Read source Q (.shrLoan vis k a inner)) (hn : ¬ P <+: Q) :
    ∃ inner', Read target Q (.shrLoan vis k a inner') ∧ Value.SharedTransform D Δ Γ S inner inner' := by
  have he := returnValueEnv_write hw
  obtain ⟨inner', hr', hp⟩ := he.sharedLoanTarget_outside hD (returnValueEnv_bindings hs)
    (returnValueEnv_read hold) hlocal
    (he.return_targetRoot_wf (returnValueEnv_bindings ht)) (returnValueEnv_read hr) (fun h => hn h.2)
  exact ⟨inner', returnValueEnv_read_inv hr', hp⟩

theorem Write.cmbTarget_shared {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target old new : Value} {P Q : PathElems}
    {k : LoanId} {a : Option Lifetime} {p c : BC.Value} {inner : Value}
    (hD : D.WellFormed) (hs : source.WellFormed D Δ Γ S ∅ true)
    (ht : target.WellFormed D Δ Γ S ∅ true) (hold : Read source P old)
    (hw : Write source P new target) (hlocal : Value.SharedTransform D Δ Γ S old new)
    (hr : Read source Q (.cyclicMutBorrow k a p c inner)) (hn : ¬ P <+: Q) :
    ∃ inner', Read target Q (.cyclicMutBorrow k a p c inner') ∧
      Value.SharedTransform D Δ Γ S inner inner' := by
  have he := returnValueEnv_write hw
  obtain ⟨inner', hr', hp⟩ := he.cyclicMutBorrowTarget_outside hD (returnValueEnv_bindings hs)
    (returnValueEnv_read hold) hlocal
    (he.return_targetRoot_wf (returnValueEnv_bindings ht)) (returnValueEnv_read hr) (fun h => hn h.2)
  exact ⟨inner', returnValueEnv_read_inv hr', hp⟩

theorem Write.crlTarget_shared {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target old new : Value} {P Q : PathElems}
    {vis : Bool} {k : LoanId} {b₀ b : Lifetime} {f : BC.Value} {ts : List BC.Value} {inner : Value}
    (hD : D.WellFormed) (hs : source.WellFormed D Δ Γ S ∅ true)
    (ht : target.WellFormed D Δ Γ S ∅ true) (hold : Read source P old)
    (hw : Write source P new target) (hlocal : Value.SharedTransform D Δ Γ S old new)
    (hr : Read source Q (.cyclicResLoan vis k b₀ b f ts inner)) (hn : ¬ P <+: Q) :
    ∃ inner', Read target Q (.cyclicResLoan vis k b₀ b f ts inner') ∧
      Value.SharedTransform D Δ Γ S inner inner' := by
  have he := returnValueEnv_write hw
  obtain ⟨inner', hr', hp⟩ := he.cyclicResLoanTarget_outside hD (returnValueEnv_bindings hs)
    (returnValueEnv_read hold) hlocal
    (he.return_targetRoot_wf (returnValueEnv_bindings ht)) (returnValueEnv_read hr) (fun h => hn h.2)
  exact ⟨inner', returnValueEnv_read_inv hr', hp⟩

private theorem Read.crb_not_prefix {source v : Value} {P Q : PathElems}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {f p : BC.Value} {ts : List BC.Value}
    (hb : Read source P (.cyclicResBorrow ℓ β₀ β f p ts)) (hr : Read source Q v)
    (hne : v ≠ .cyclicResBorrow ℓ β₀ β f p ts) : ¬ P <+: Q := by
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

theorem Write.ifThenElse_target_source {old new v' : Value} {Q : PathElems}
    {s : SymbolId} {b : Bool} {τ : BC.Value} (hQ : Q ≠ [])
    (h : Write old Q new (.ifThenElse s b v' τ)) : ∃ u, old = .ifThenElse s b u τ := by
  cases h with
  | base hP _ => exact (hQ hP).elim
  | ifThenElse hv _ ht _ =>
      subst hv
      cases ht
      exact ⟨_, rfl⟩
  | var _ _ hout _ | derefBox _ _ hout _ | derefMutBorrow _ _ hout _
  | deadMutBorrow _ _ hout _ | cyclicMutBorrow _ _ hout _ | deadShrBorrow _ _ hout _
  | virtualMutLoan _ _ hout _ | fakeMutLoan _ _ hout _ | bot _ _ hout _ | shrLoan _ _ hout _
  | activatedResBorrow _ _ hout _ | resLoan _ _ hout _ | activatedResLoan _ _ hout _
  | cyclicResLoan _ _ hout _ | fieldTuple _ _ _ hout _ | fieldAdt _ _ _ hout _ => cases hout

theorem Write.guardsKnown {v new out : Value} {P : PathElems}
    (hwrite : Write v P new out) (hv : Value.GuardsKnown S v)
    (hn : Value.GuardsKnown S new) : Value.GuardsKnown S out := by
  intro R s b v' τ hr
  rcases hwrite.read_cases hr with ⟨_, hr'⟩ | ⟨Q, _, hr'⟩ | ⟨Q, _, hQ, old, hold, hwo⟩
  · exact hv hr'
  · exact hn hr'
  · obtain ⟨u, rfl⟩ := Write.ifThenElse_target_source hQ hwo
    exact hv hold

section SharedTargets

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
  {Ω Ω' : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
  {β_b β'_l : Option Lifetime} {f_l f_b p : BC.Value} {ts_l ts_b : List BC.Value}
  {current cut returned : Value} {P : PathElems}
  (hwf : Env.WellFormed D Δ Γ S Ω true)
  (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l current))
  (hborrow : Read current P (.cyclicResBorrow ℓ β₀ β_b f_b p ts_b))
  (hcut : Write current P (.deadMutBorrow none f_b (latestFuture p ts_b) none) cut)
  (hwCut : cut.WellFormed D Δ Γ S ∅ true)
  (hlinks : SequenceLinks D Δ Γ S Ω.loanSet cut returned)
  (hwrite : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l returned else returned) Ω')
  (hbindings : ∀ b ∈ Ω'.bindings, b.2.WellFormed D Δ Γ S ∅ true)
  (hlocalCut : Value.SharedTransform D Δ Γ S (.cyclicResBorrow ℓ β₀ β_b f_b p ts_b)
    (.deadMutBorrow none f_b (latestFuture p ts_b) none))
  (hlocalRoot : Value.SharedTransform D Δ Γ S (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l current)
    (if vis then .fakeMutLoan β'_l returned else returned))

include hwf hloan hborrow hcut hwCut hlinks hwrite hbindings hlocalCut hlocalRoot in
private theorem return_sharedLoan_target
    {π : Path} {visible : Bool} {k : LoanId} {a : Option Lifetime} {inner : Value}
    (hr : EnvRead Ω π (.shrLoan visible k a inner)) (hu : UsableSharedLifetime Γ a) :
    ∃ π' visible' b inner', EnvRead Ω' π' (.shrLoan visible' k b inner') ∧
      BC.LftLe Γ a b ∧ Value.SharedTransform D Δ Γ S inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    have hn := hborrow.crb_not_prefix hi (by intro he; cases he)
    have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hloan).2.2.2.1
    obtain ⟨innerCut, hcutRead, hcutShared⟩ := hcut.sharedLoanTarget_shared hwf.declsWf
      hwCurrent hwCut hborrow hlocalCut hi hn
    obtain ⟨R, visible', b, inner', ht, hbranch, hle, hsteps⟩ := hlinks.sharedLoanTargets.read hcutRead hu
    obtain ⟨Α_i, hwi⟩ := hcutShared.targetWf
    obtain ⟨π', hr'⟩ := hwrite.returned_read ht
    have hguardCut : Value.GuardsKnown S cut :=
      Write.guardsKnown hcut (Value.GuardsKnown.child (e := .loan) (hwf.guardsKnown hloan) rfl)
        Value.GuardsKnown.deadMutBorrow_none
    exact ⟨π', visible', b, inner', hr', hle,
      hcutShared.trans (hsteps.toSharedTransform hwf.declsWf hwi
        (hguardCut.read (hcutRead.append (.shrLoan rfl rfl (.base rfl rfl)))))⟩
  · obtain ⟨inner', hr', hs⟩ := hwrite.sharedLoanTarget_outside hwf.declsWf hwf.bindingsWf hloan
      hlocalRoot (hwrite.return_targetRoot_wf hbindings) hr hp
    exact ⟨π, visible, a, inner', hr', .refl rfl, hs⟩

include hwf hloan hborrow hcut hwCut hlinks hwrite hbindings hlocalCut hlocalRoot in
private theorem return_cmb_target
    {π : Path} {k : LoanId} {a : Option Lifetime} {promise currentType : BC.Value} {inner : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow k a promise currentType inner)) :
    ∃ π' b promise' currentType' inner',
      EnvRead Ω' π' (.cyclicMutBorrow k b promise' currentType' inner') ∧
      Value.SharedTransform D Δ Γ S inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    have hn := hborrow.crb_not_prefix hi (by intro he; cases he)
    have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hloan).2.2.2.1
    obtain ⟨innerCut, hcutRead, hcutShared⟩ := hcut.cmbTarget_shared hwf.declsWf
      hwCurrent hwCut hborrow hlocalCut hi hn
    obtain ⟨R, b, promise', currentType', ht, htrace⟩ := hlinks.cyclicLinks.borrowTarget hcutRead
    obtain ⟨π', hr'⟩ := hwrite.returned_read ht
    exact ⟨π', b, promise', currentType', innerCut, hr', hcutShared⟩
  · obtain ⟨inner', hr', hs⟩ := hwrite.cyclicMutBorrowTarget_outside hwf.declsWf hwf.bindingsWf hloan
      hlocalRoot (hwrite.return_targetRoot_wf hbindings) hr hp
    exact ⟨π, a, promise, currentType, inner', hr', hs⟩

include hwf hloan hborrow hcut hwCut hlinks hwrite hbindings hlocalCut hlocalRoot in
private theorem return_crl_target (hdead : BC.LftDead Γ (some β₀))
    {π : Path} {visible : Bool} {k : LoanId} {a₀ a : Lifetime}
    {future : BC.Value} {suffix : List BC.Value} {inner : Value}
    (hr : EnvRead Ω π (.cyclicResLoan visible k a₀ a future suffix inner)) (hlive : BC.LftLive Γ a₀) :
    ∃ π' visible' b suffix' inner',
      EnvRead Ω' π' (.cyclicResLoan visible' k a₀ b future suffix' inner') ∧
      Value.SharedTransform D Δ Γ S inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he; exact hdead.not_live hlive)
    have hn := hborrow.crb_not_prefix hi (by intro he; cases he)
    have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hloan).2.2.2.1
    obtain ⟨innerCut, hcutRead, hcutShared⟩ := hcut.crlTarget_shared hwf.declsWf
      hwCurrent hwCut hborrow hlocalCut hi hn
    obtain ⟨R, visible', b, suffix', ht⟩ := hlinks.cyclicResLoanTarget hcutRead
    obtain ⟨π', hr'⟩ := hwrite.returned_read ht
    exact ⟨π', visible', b, suffix', innerCut, hr', hcutShared⟩
  · obtain ⟨inner', hr', hs⟩ := hwrite.cyclicResLoanTarget_outside hwf.declsWf hwf.bindingsWf hloan
      hlocalRoot (hwrite.return_targetRoot_wf hbindings) hr hp
    exact ⟨π, visible, a, suffix, inner', hr', hs⟩

end SharedTargets

private theorem sequence_return_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {source target : Value} {ts : List BC.Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ Γ S Α true)
    (h : subtypedValSequence D Δ Γ Α Λ S source ts target) :
    target.WellFormed D Δ Γ S Α true := by
  induction ts generalizing Λ source with
  | nil =>
      change source = target at h
      subst target
      exact hw
  | cons t ts ih =>
      obtain ⟨next, hs, ht, hrest⟩ := h
      exact ih (hw.subtype hD hs) hrest

theorem SubtypeSteps.guardsKnown_return {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v w : Value}
    (h : SubtypeSteps D Δ Γ S v w) : Value.GuardsKnown S v → Value.GuardsKnown S w := by
  induction h with
  | refl => exact id
  | step hs => exact hs.guardsKnown
  | trans _ _ ih₀ ih₁ => exact fun hv => ih₁ (ih₀ hv)

private theorem sequence_return_views {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {source target : Value} {f : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ Γ S Α true)
    (ht : HasType D Δ Γ Α source f) (hdecl : subtypeSequence D Δ Γ Α f ts)
    (hguard : Value.GuardsKnown S source)
    (h : subtypedValSequence D Δ Γ Α Λ S source (f :: ts) target) :
    ∀ σ ∈ f :: ts, SharedSubtypeVT D Δ Γ S target σ := by
  intro σ hσ
  have hs := BC.Subtype.trans ht (hdecl.mem_subtype hσ)
  have hv := SharedSubtypeVT.trans hD hw (hw.shared_toBC hD) (hs.toShared hD hw.toBC)
  exact h.subtypeSteps.sharedSubtype hD ⟨Α, hw⟩ hguard hv

theorem Env.returnReserved_sbToSl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b β'_l : Option Lifetime} {f_l f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current cut v_p v_f : Value} {P : PathElems}
    (hwf : Env.WellFormed D Δ Γ S Ω true)
    (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l current))
    (hborrow : Read current P (.cyclicResBorrow ℓ β₀ β_b f_b p ts_b))
    (hcut : Write current P (.deadMutBorrow none f_b (latestFuture p ts_b) none) cut)
    (hwCut : cut.WellFormed D Δ Γ S ∅ true)
    (hseqP : subtypedValSequence D Δ Γ ∅ Ω.loanSet S cut (p :: ts_b) v_p)
    (hseqF : subtypedValSequence D Δ Γ (Ω.alphaAt π_l) Ω.loanSet S v_p (f_l :: ts_l) v_f)
    (htypeF : HasType D Δ Γ ∅ v_p f_l)
    (htoF : v_f.toBC = latestFuture f_l ts_l)
    (hwF : v_f.WellFormed D Δ Γ S (Ω.alphaAt π_l) true)
    (hdead : BC.LftDead Γ (some β₀))
    (hwrite : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω')
    (hbindings : ∀ b ∈ Ω'.bindings, b.2.WellFormed D Δ Γ S ∅ true)
    (hnosb : Ω.NoHardShrBorrow Γ) :
    ∀ {π_b k Q a₀ initial b t},
      EnvRead Ω' π_b (.shrBorrow k Q a₀ initial b t) →
      ∃ π_l' π' visible β loan value,
        EnvRead Ω' π_l' (.shrLoan visible k β loan) ∧ BC.LftLe Γ (some a₀) β ∧
        PlaceEval Γ Ω' (π_l' ++ [PathElem.loan]) loan Q (.deref a₀) value π' ∧
        SharedSubtypeVT D Δ Γ S value initial := by
  have hD := hwf.declsWf
  have hwLoan := Env.wellFormed_read_at hwf.bindingsWf hloan
  have hwBorrow := hwLoan.2.2.2.1.read_at hborrow
  have hlocalCut := Value.SharedTransform.cut_cyclicResBorrow hD hwBorrow hdead
  have hwP := sequence_return_wf hD hwCut hseqP
  have hguardCurrent : Value.GuardsKnown S current := fun hread => by
    simp only [SymbolFacts.guard,
      hwf.guardFacts ((hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))).append hread)]
  have hguardCut : Value.GuardsKnown S cut :=
    Write.guardsKnown hcut hguardCurrent Value.GuardsKnown.deadMutBorrow_none
  have hguardP : Value.GuardsKnown S v_p := hseqP.subtypeSteps.guardsKnown_return hguardCut
  have hguardF : Value.GuardsKnown S v_f := hseqF.subtypeSteps.guardsKnown_return hguardP
  have hviews : ∀ σ ∈ f_l :: ts_l, SharedSubtypeVT D Δ Γ S v_f σ :=
    sequence_return_views hD hwP.of_empty_alpha
      (htypeF.mono_alpha (Finset.empty_subset _)) hwLoan.2.2.1 hguardP hseqF
  have hlocalRoot := Value.SharedTransform.return_cyclicResLoan (β'_l := β'_l) hD hwLoan hwF htoF
    hviews hguardF
  have hlinksP := subtypedValSequence.links hD hwCut hseqP
  have hlinksF := subtypedValSequence.links hD hwP.of_empty_alpha hseqF
  have hlinks := hlinksP.compose hD hwCut hlinksF
  intro π_b k Q a₀ initial b t hr
  exact Env.sbToSl_of_live_targets
    (return_sharedLoan_target hwf hloan hborrow hcut hwCut hlinks hwrite hbindings hlocalCut hlocalRoot)
    (return_cmb_target hwf hloan hborrow hcut hwCut hlinks hwrite hbindings hlocalCut hlocalRoot)
    (return_crl_target hwf hloan hborrow hcut hwCut hlinks hwrite hbindings hlocalCut hlocalRoot hdead)
    (Env.cyclicResBorrow_return_sharedBorrow_origin hloan hcut hlinksP hlinksF hwrite)
    hwf (fun hs _ => hnosb hs) hr

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Typing.ReservedInitialProjection
public import BorrowCheck.BC.Proofs.HR.WellFormedV
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

/-- A proof-only path through type-level loans that can be erased in shared
    subtyping. It does not denote a runtime activation or physical write. -/
inductive InitialLoanPath (Γ : LftCtx) : Ty → Ty → Prop where
  | refl : ∀ {v w}, w = v → InitialLoanPath Γ v w
  | mutLoan : ∀ {v c w} {α : Option Lifetime}, v = .mutLoan α c → LftDead Γ α →
      InitialLoanPath Γ c w → InitialLoanPath Γ v w
  | shrLoan : ∀ {v c w} {α : Option Lifetime}, v = .shrLoan α c →
      InitialLoanPath Γ c w → InitialLoanPath Γ v w
  | resLoan : ∀ {v c w p current} {α β : Option Lifetime},
      v = .resLoan α p current β c → LftDead Γ β →
      InitialLoanPath Γ c w → InitialLoanPath Γ v w

theorem InitialLoanPath.trans {Γ : LftCtx} {u v w : Ty}
    (h : InitialLoanPath Γ u v) (h' : InitialLoanPath Γ v w) :
    InitialLoanPath Γ u w := by
  induction h with
  | refl he => subst he; exact h'
  | mutLoan he hd hi ih => exact .mutLoan he hd (ih h')
  | shrLoan he hi ih => exact .shrLoan he (ih h')
  | resLoan he hd hi ih => exact .resLoan he hd (ih h')

theorem InitialLoanPath.wellFormed {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Ty}
    (h : InitialLoanPath Γ v w) (hw : v.WellFormed D Δ) : w.WellFormed D Δ := by
  induction h with
  | refl he => subst he; exact hw
  | mutLoan he hd hi ih =>
      subst he
      exact ih (Ty.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan he hi ih =>
      subst he
      exact ih (Ty.WellFormed.shrLoan_iff.mp hw).1
  | resLoan he hd hi ih =>
      subst he
      exact ih (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1

theorem InitialLoanPath.wellFormedL {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Ty}
    (h : InitialLoanPath Γ v w) (hw : v.WellFormedL D Δ) : w.WellFormedL D Δ := by
  induction h with
  | refl he => subst he; exact hw
  | mutLoan he hd hi ih =>
      subst he
      exact ih (Ty.WellFormedL.mutLoan_iff.mp hw)
  | shrLoan he hi ih =>
      subst he
      exact ih (Ty.WellFormedL.shrLoan_iff.mp hw)
  | resLoan he hd hi ih =>
      subst he
      exact ih (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2

/-- Local closedness is inherited along an initial loan path. -/
theorem InitialLoanPath.closedIn {Γ : LftCtx} {v w : Ty}
    (h : InitialLoanPath Γ v w) (hlc : v.ClosedIn []) : w.ClosedIn [] := by
  induction h with
  | refl he => subst he; exact hlc
  | mutLoan he hd hi ih =>
      subst he
      exact ih hlc.2
  | shrLoan he hi ih =>
      subst he
      exact ih hlc.2
  | resLoan he hd hi ih =>
      subst he
      exact ih hlc.2.2.2.2

theorem InitialLoanPath.toShared {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Ty}
    (h : InitialLoanPath Γ v w) (hw : v.WellFormed D Δ) : SharedSubtype D Δ Γ v w := by
  induction h with
  | refl he => exact .reflOld he.symm
  | mutLoan he hd hi ih =>
      subst he
      exact .mutLoanDeadLeftOld rfl rfl (by decide) hd (ih (Ty.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoan he hi ih =>
      subst he
      exact .sharedShrLoanLeftOld rfl rfl rfl (ih (Ty.WellFormed.shrLoan_iff.mp hw).1)
  | resLoan he hd hi ih =>
      subst he
      have hh := Ty.WellFormed.resLoan_iff.mp hw
      apply SubtypeM.trans
        (.resLoan rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl) (.refl))
      exact SubtypeM.trans (.sharedResLoanActivate rfl rfl rfl (.emptyDead rfl) hh.1 (hh.1.symm.trans hh.2.1))
        (.mutLoanDeadLeftOld rfl rfl (by decide) hd (ih hh.2.2.2.2.1))

/-- A property of the free lifetime of a coerced optional lifetime. -/
theorem LftVar.exists_monadLift_iff {a : Option Lifetime} {P : Option Lifetime → Prop} :
    (∃ b, (a >>= fun x => pure (LftVar.free x)) = LftVar.ofOpt b ∧ P b) ↔ P a := by
  simp only [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj, exists_eq_left']

/-- The coercion of optional free lifetimes is injective. -/
theorem LftVar.monadLift_eq_ofOpt_iff {a b : Option Lifetime} :
    (a >>= fun x => pure (LftVar.free x)) = LftVar.ofOpt b ↔ a = b := by
  rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj]

/-- A coerced optional free lifetime is closed. -/
theorem LftVar.closed_monadLift (a : Option Lifetime) :
    LftVar.Closed (a >>= fun x => pure (LftVar.free x)) := by
  rw [LftVar.monadLift_eq_ofOpt]
  exact LftVar.closed_ofOpt a

private def FutureObservation (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (future : Ty) : Ty → Prop
  | .mutLoan α c =>
      (∃ a, α = LftVar.ofOpt a ∧ LftDead Γ a) ∧ FutureObservation D Δ Γ future c
  | .shrLoan α c => LftVar.Closed α ∧ FutureObservation D Δ Γ future c
  | .resLoan α _ _ β f =>
      LftVar.Closed α ∧ (∃ b, β = LftVar.ofOpt b ∧ LftDead Γ b) ∧
        FutureObservation D Δ Γ future f
  | source@(.mutBorrow α _ _) | source@(.shrBorrow α _) =>
      (∃ a, α = LftVar.ofOpt a ∧ ¬ LftDead Γ a) ∧ SharedSubtype D Δ Γ source future
  | source@(.resBorrow α _ β _) =>
      (∃ a, α = LftVar.ofOpt a ∧ LftDead Γ a) ∧ (∃ b, β = LftVar.ofOpt b ∧ ¬ LftDead Γ b) ∧
        SharedSubtype D Δ Γ source future
  | source@(.box _) | source@(.tuple _) | source@(.adt ..) | source@(.cons ..)
  | source@(.variants ..) =>
      SharedSubtype D Δ Γ source future
  | _ => False

private theorem FutureObservation.backward
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target future : Ty}
    (h : SharedSubtype D Δ Γ source target) (ho : FutureObservation D Δ Γ future target) :
    FutureObservation D Δ Γ future source := by
  revert ho
  have hₘ : SubtypeM _ _ _ ∅ .shared _ _ := h
  clear h
  generalize (∅ : LftSet) = Α at hₘ
  induction hₘ using SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
  | literalValue hs ht =>
      subst ht
      intro ho
      simp only [Literal.Val.toType, FutureObservation] at ho
  | symbolicElim hs ht | symbolicSubtype hs ht =>
      subst ht
      exact fun ho => ho.elim
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst ht
      exact fun ho => ho.elim
  | refl he => subst he; exact id
  | transRule h₀ h₁ ih₀ ih₁ => exact fun ho => ih₀ (ih₁ ho)
  | mutLoan hs ht hl hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.exists_monadLift_iff.mpr ((LftVar.exists_monadLift_iff.mp ho.1).leDead hl), ih ho.2⟩
  | shrLoan hs ht _ hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho.2⟩
  | sharedResLoan hs ht hα hβ hp hc hf ihc ihf =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _,
        LftVar.exists_monadLift_iff.mpr ((LftVar.exists_monadLift_iff.mp ho.2.1).leDead hβ), ihf ho.2.2⟩
  | sharedResLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ho⟩
  | resLoanDeadRight hs ht hd hp hf =>
      subst hs; subst ht
      exact fun ho => ho.2
  | mutLoanDeadLeft hs ht hd hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.exists_monadLift_iff.mpr hd, ih ho⟩
  | sharedShrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho⟩
  | sharedMutLoanRight hs ht hi ih =>
      subst hs; subst ht
      intro ho
      rw [LftCtx.kill_eq_of_dead (LftVar.exists_monadLift_iff.mp ho.1)] at ih
      exact ih ho.2
  | shrLoanRight hs ht hi ih =>
      subst hs; subst ht
      exact fun ho => ih ho.2
  | mutBorrow hs ht hl hc hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.exists_monadLift_iff.mpr (fun hd => LftVar.exists_monadLift_iff.mp ho.1 (hd.leDead hl)),
        SubtypeM.trans (.mutBorrow rfl rfl hl hc (hi.shared_change_alpha _)) ho.2⟩
  | shrBorrow hs ht hl hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.exists_monadLift_iff.mpr (fun hd => LftVar.exists_monadLift_iff.mp ho.1 (hd.leDead hl)),
        SubtypeM.trans (.shrBorrow rfl rfl hl hi) ho.2⟩
  | resBorrow hs ht hα hβ hp hf ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.exists_monadLift_iff.mpr ((LftVar.exists_monadLift_iff.mp ho.1).leDead hα),
        LftVar.exists_monadLift_iff.mpr (fun hd => LftVar.exists_monadLift_iff.mp ho.2.1 (hd.leDead hβ)),
        SubtypeM.trans (.resBorrow rfl rfl hα hβ (hp.shared_change_alpha _) hf) ho.2.2⟩
  | resBorrowActivate hs ht hd =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.exists_monadLift_iff.mpr hd, ho.1,
        SubtypeM.trans (.resBorrowActivate rfl rfl (by decide) hd) ho.2⟩
  | resBorrowRight hs ht =>
      subst hs; subst ht
      exact fun ho => ⟨ho.2.1, SubtypeM.trans (.resBorrowRight rfl rfl) ho.2.2⟩
  | box hs ht hi ih =>
      subst hs; subst ht
      exact fun ho => SubtypeM.trans (.box rfl rfl (hi.shared_change_alpha ∅)) ho
  | tuple hs ht hn hi ih =>
      subst hs; subst ht
      exact fun ho => SubtypeM.trans (.tuple rfl rfl hn (fun k hk => (hi k hk).shared_change_alpha ∅))
          ho
  | sharedBot hs ht hc =>
      subst ht
      intro ho
      exact ho.elim
  | mutBorrowDeadRight hs ht hd | sharedMutBorrowDeadRight hs ht hd =>
      subst ht
      intro ho
      exact absurd hd (LftVar.exists_monadLift_iff.mp ho.1)
  | shrBorrowDeadRight hs ht hd | sharedShrBorrowDeadRight hs ht hd =>
      subst ht
      intro ho
      exact absurd hd (LftVar.exists_monadLift_iff.mp ho.1)
  | adt hs ht hT hlenα hα hlenτ hτ _ =>
      subst hs; subst ht
      exact fun ho => SubtypeM.trans (.adtOld rfl rfl hT hlenα hα hlenτ hτ) ho
  | cons hs ht hlenτ hτ hlenf hf ih =>
      subst hs; subst ht
      exact fun ho => SubtypeM.trans (.cons rfl rfl hlenτ hτ hlenf (fun k hk => (hf k
          hk).shared_change_alpha ∅)) ho
  | consAdt hs ht hT hα hlenτ hτ hn hfields hlenf hf _ harity hex =>
      subst hs; subst ht
      exact fun ho => SubtypeM.trans (.consAdtOld rfl rfl hT hα hlenτ hτ hn hfields hlenf (fun k
          hk => (hf k hk).shared_change_alpha ∅) harity hex) ho
  | adtStruct hs ht hT hα hone hlenτ hτ hfields hlenf hf _ harity hex =>
      subst hs; subst ht
      exact fun ho => SubtypeM.trans (.adtStructOld rfl rfl hT hα hone hlenτ hτ hfields
          hlenf (fun k hk => (hf k hk).shared_change_alpha ∅) harity hex) ho
  | variants hs ht hT hlenτ harity hτs hV hV' hnone hlenυ hυs hσ hlen hcomp _ =>
      subst hs; subst ht
      exact fun ho => SubtypeM.trans (.variants rfl rfl hT hlenτ harity hτs hV hV' hnone hlenυ
        (fun n υs υs' h k hk hk' => (hυs n υs υs' h k hk hk').shared_change_alpha ∅) hσ hlen
        hcomp) ho
  | consVariants hs ht hT hV hn hnone =>
      subst hs; subst ht
      exact fun ho => SubtypeM.trans (.consVariants rfl rfl hT hV hn hnone) ho
  | variantsCons hs ht hT hV hlenτ hτs hn hnone hlenυ hυs _ =>
      subst hs; subst ht
      exact fun ho => SubtypeM.trans (.variantsCons rfl rfl hT hV hlenτ hτs hn hnone hlenυ
        (fun k hk => (hυs k hk).shared_change_alpha ∅)) ho
  | variantsAdt hs ht hT hα hlenτ harity hτs hV hex hσ hlen hυs _ =>
      subst hs; subst ht
      exact fun ho => SubtypeM.trans (.variantsAdt rfl rfl hT hα hlenτ harity hτs hV hex hσ hlen
        (fun n υs h k hk hk' => (hυs n υs h k hk hk').shared_change_alpha ∅)) ho
  | fnPtr _ _ _ hv₁ =>
      obtain ⟨_, _, _, rfl⟩ := BorrowCheck.BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₁
      exact fun ho => ho.elim
  | covariant hs ih | contravariant hs ih | invariant hs hs' ih ih' => trivial

  | shrLoanSubsumed hs ht _ _ hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho⟩
  | shrLoanDeadLeft hs ht _ hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho⟩
  | mutLoanRight hs ht hi ih =>
      subst hs; subst ht
      intro ho
      exact ih ho.2
  | mutLoanRightForget hs ht hi _ ih =>
      subst hs; subst ht
      intro ho
      rw [LftCtx.kill_eq_of_dead (LftVar.exists_monadLift_iff.mp ho.1)] at ih
      exact ih ho.2
  | bot hs ht _ hc =>
      subst ht
      intro ho
      exact ho.elim
  | resLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ho⟩
  | resLoan hs ht hα hβ hp hc hf _ ihc ihf =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _,
        LftVar.exists_monadLift_iff.mpr ((LftVar.exists_monadLift_iff.mp ho.2.1).leDead hβ), ihf ho.2.2⟩
private theorem FutureObservation.toShared
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty}
    (h : FutureObservation D Δ Γ target source) (hw : source.WellFormed D Δ) :
    SharedSubtype D Δ Γ source target := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | mutLoan α c =>
      obtain ⟨a, rfl, hd⟩ := h.1
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .mutLoanDeadLeftOld rfl rfl (by decide) hd
        (FutureObservation.toShared h.2 (Ty.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoan α c =>
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h.1
      rw [← LftVar.monadLift_eq_ofOpt]
      exact .sharedShrLoanLeftOld rfl rfl rfl
        (FutureObservation.toShared (source := c) h.2 (Ty.WellFormed.shrLoan_iff.mp hw).1)
  | resLoan α p c β f =>
      have hh := Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h.1
      obtain ⟨b, rfl, hd⟩ := h.2.1
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b]
      apply SubtypeM.trans
        (.resLoan (α' := none) (β' := b) rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl)
          (.refl) (.refl))
      exact SubtypeM.trans (.sharedResLoanActivate rfl rfl rfl (.emptyDead rfl) hh.1 (hh.1.symm.trans hh.2.1))
        (.mutLoanDeadLeftOld rfl rfl (by decide) hd (FutureObservation.toShared h.2.2 hh.2.2.2.2.1))
  | mutBorrow | shrBorrow => exact h.2
  | resBorrow => exact h.2.2
  | box | tuple | adt | cons | variants => exact h
  | lit | var | bot | fnPtr => exact h.elim
termination_by sizeOf source

private theorem FutureObservation.along
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source projected target : Ty}
    (hp : InitialLoanPath Γ source projected)
    (h : FutureObservation D Δ Γ target source) :
    FutureObservation D Δ Γ target projected := by
  induction hp with
  | refl he => subst he; exact h
  | mutLoan he hd hi ih => subst he; exact ih h.2
  | shrLoan he hi ih => subst he; exact ih h.2
  | resLoan he hd hi ih => subst he; exact ih h.2.2

theorem InitialLoanPath.project_observation
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source projected target : Ty}
    (hp : InitialLoanPath Γ source projected) (hw : source.WellFormed D Δ)
    (h : SharedSubtype D Δ Γ source target)
    (hl : target.ValidLifetimes Γ) (hc : target.Closed)
    (ho : match target with
      | .box _ | .tuple _ | .adt .. | .cons .. | .variants .. | .mutBorrow (some _) _ _
      | .shrBorrow (some _) _ => True
      | _ => False) :
    SharedSubtype D Δ Γ projected target := by
  have ht : FutureObservation D Δ Γ target target := by
    cases target with
    | symbolic | ifThenElse => cases ho
    | box | tuple | adt | cons | variants => exact .refl
    | mutBorrow α p c =>
        rcases α with _ | (a | b)
        · cases ho
        · have ha : LftLive Γ a := LftValid_some.mp (Ty.ValidLifetimes_mutBorrow.mp hl).1
          exact ⟨⟨some a, rfl, fun hd => hd.not_live ha⟩, .refl⟩
        · simp [Ty.Closed, Ty.ClosedIn, LftVar.ClosedIn] at hc
    | shrBorrow α c =>
        rcases α with _ | (a | b)
        · cases ho
        · have ha : LftLive Γ a := LftValid_some.mp (Ty.ValidLifetimes_shrBorrow.mp hl).1
          exact ⟨⟨some a, rfl, fun hd => hd.not_live ha⟩, .refl⟩
        · simp [Ty.Closed, Ty.ClosedIn, LftVar.ClosedIn] at hc
    | lit | var | mutLoan | shrLoan | resLoan | resBorrow | bot | fnPtr => cases ho
  exact (FutureObservation.along hp (FutureObservation.backward h ht)).toShared
    (hp.wellFormed hw)

theorem InitialLoanPath.borrowCurrent_eq {Γ : LftCtx} {source target : Ty}
    (h : InitialLoanPath Γ source target) : source.borrowCurrent = target.borrowCurrent := by
  induction h with
  | refl he => subst he; rfl
  | mutLoan he hd hi ih | shrLoan he hi ih | resLoan he hd hi ih => subst he; exact ih

theorem InitialLoanPath.size_le {Γ : LftCtx} {source target : Ty}
    (h : InitialLoanPath Γ source target) : sizeOf target ≤ sizeOf source := by
  induction h with
  | refl he => subst he; exact Nat.le_refl _
  | mutLoan he hd hi ih | shrLoan he hi ih | resLoan he hd hi ih =>
      subst he
      simp only [Ty.mutLoan.sizeOf_spec, Ty.shrLoan.sizeOf_spec, Ty.resLoan.sizeOf_spec]
      omega

private def LiveInitialLoan (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (observer : Lifetime) (promise current future : Ty) : Ty → Prop
  | .resLoan α p c β f =>
      ∃ a b, α = LftVar.ofOpt a ∧ β = LftVar.ofOpt b ∧
        ((¬ LftDead Γ a ∧ LftGe Γ a (some observer) ∧ LftDead Γ b ∧
          (promise.WellFormed D Δ → Compat D p promise) ∧ SharedSubtype D Δ Γ c current ∧
          SharedSubtype D Δ Γ f future) ∨
        (LftDead Γ b ∧ LiveInitialLoan D Δ Γ observer promise current future f))
  | .mutLoan α c =>
      (∃ a, α = LftVar.ofOpt a ∧ LftDead Γ a) ∧
        LiveInitialLoan D Δ Γ observer promise current future c
  | .shrLoan α c => LftVar.Closed α ∧ LiveInitialLoan D Δ Γ observer promise current future c
  | _ => False

private theorem LiveInitialLoan.backward
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {promise current future source target : Ty}
    (h : SharedSubtype D Δ Γ source target) (hD : D.WellFormed)
    (ho : LiveInitialLoan D Δ Γ observer promise current future target) :
    LiveInitialLoan D Δ Γ observer promise current future source := by
  revert ho
  have hₘ : SubtypeM _ _ _ ∅ .shared _ _ := h
  clear h
  generalize (∅ : LftSet) = Α at hₘ
  induction hₘ using SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
  | literalValue hs ht =>
      subst ht
      intro ho
      simp only [Literal.Val.toType, LiveInitialLoan] at ho
  | symbolicElim hs ht | symbolicSubtype hs ht =>
      subst ht
      exact fun ho => ho.elim
  | ifThenElse hs ht h₀ h₁ ih₀ ih₁ =>
      subst ht
      exact fun ho => ho.elim
  | refl he => subst he; exact id
  | transRule h₀ h₁ ih₀ ih₁ => exact fun ho => ih₀ (ih₁ ho)
  | sharedResLoan hs ht hα hβ hp hc hf ihc ihf =>
      subst hs; subst ht
      intro ho
      obtain ⟨a, b, ha, hb, ho⟩ := ho
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
      refine ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _, ?_⟩
      rcases ho with ho | ⟨hd, ho⟩
      · exact .inl ⟨fun hd => ho.1 (hd.leDead hα), .trans ho.2.1 hα,
          ho.2.2.1.leDead hβ, fun hwp => hp.trans (ho.2.2.2.1 hwp),
          SubtypeM.trans (hc.shared_change_alpha ∅) ho.2.2.2.2.1,
          SubtypeM.trans (hf.shared_change_alpha ∅) ho.2.2.2.2.2⟩
      · exact .inr ⟨hd.leDead hβ, ihf ho⟩
  | sharedResLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact fun ho => ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _,
        .inr ⟨LftVar.exists_monadLift_iff.mp ho.1, ho.2⟩⟩
  | resLoanDeadRight hs ht hd hp hf =>
      subst hs; subst ht
      intro ho
      obtain ⟨a, b, ha, hb, ho⟩ := ho
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
      rcases ho with ho | ho
      · exact (ho.1 hd).elim
      · exact ⟨LftVar.exists_monadLift_iff.mpr ho.1, ho.2⟩
  | mutLoan hs ht hl hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.exists_monadLift_iff.mpr ((LftVar.exists_monadLift_iff.mp ho.1).leDead hl), ih ho.2⟩
  | shrLoan hs ht _ hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho.2⟩
  | mutLoanDeadLeft hs ht hd hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.exists_monadLift_iff.mpr hd, ih ho⟩
  | sharedShrLoanLeft hs ht hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho⟩
  | sharedMutLoanRight hs ht hi ih =>
      subst hs; subst ht
      intro ho
      rw [LftCtx.kill_eq_of_dead (LftVar.exists_monadLift_iff.mp ho.1)] at ih
      exact ih ho.2
  | shrLoanRight hs ht hi ih =>
      subst hs; subst ht
      exact fun ho => ih ho.2
  | mutBorrow hs ht | shrBorrow hs ht | resBorrow hs ht
  | resBorrowActivate hs ht | resBorrowRight hs ht
  | box hs ht | tuple hs ht | adt hs ht | cons hs ht | consAdt hs ht
  | adtStruct hs ht | sharedBot hs ht | bot hs ht _
  | variants hs ht | consVariants hs ht | variantsCons hs ht | variantsAdt hs ht
  | mutBorrowDeadRight hs ht | sharedMutBorrowDeadRight hs ht
  | shrBorrowDeadRight hs ht | sharedShrBorrowDeadRight hs ht =>
      subst ht
      intro ho
      exact ho.elim
  | fnPtr _ _ _ hv₁ =>
      obtain ⟨_, _, _, rfl⟩ := BorrowCheck.BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₁
      exact fun ho => ho.elim
  | covariant hs ih | contravariant hs ih | invariant hs hs' ih ih' => trivial

  | shrLoanSubsumed hs ht _ _ hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho⟩
  | shrLoanDeadLeft hs ht _ hi ih =>
      subst hs; subst ht
      exact fun ho => ⟨LftVar.closed_monadLift _, ih ho⟩
  | mutLoanRight hs ht hi ih =>
      subst hs; subst ht
      intro ho
      exact ih ho.2
  | mutLoanRightForget hs ht hi _ ih =>
      subst hs; subst ht
      intro ho
      rw [LftCtx.kill_eq_of_dead (LftVar.exists_monadLift_iff.mp ho.1)] at ih
      exact ih ho.2
  | resLoanActivate hs ht hd hp hf =>
      subst hs; subst ht
      exact fun ho => ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _,
        .inr ⟨LftVar.exists_monadLift_iff.mp ho.1, ho.2⟩⟩
  | resLoan hs ht hα hβ hp hc hf _ ihc ihf =>
      subst hs; subst ht
      intro ho
      obtain ⟨a, b, ha, hb, ho⟩ := ho
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
      obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
      refine ⟨_, _, LftVar.monadLift_eq_ofOpt _, LftVar.monadLift_eq_ofOpt _, ?_⟩
      rcases ho with ho | ⟨hd, ho⟩
      · exact .inl ⟨fun hd => ho.1 (hd.leDead hα), .trans ho.2.1 hα,
          ho.2.2.1.leDead hβ, fun hwp =>
            (SubtypeM.toCompat hD hp ((ho.2.2.2.1 hwp).wf_bwd hD hwp)).symm.trans
              (ho.2.2.2.1 hwp),
          SubtypeM.trans (hc.shared_change_alpha ∅) ho.2.2.2.2.1, SubtypeM.trans (hf.shared_change_alpha
              ∅) ho.2.2.2.2.2⟩
      · exact .inr ⟨hd.leDead hβ, ihf ho⟩
private theorem LiveInitialLoan.extract
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {promise current future source : Ty}
    (h : LiveInitialLoan D Δ Γ observer promise current future source) :
    ∃ (α : Option Lifetime) (p c : Ty) (β : Option Lifetime) (f : Ty),
      InitialLoanPath Γ source (.resLoan α p c β f) ∧
      LftGe Γ α (some observer) ∧ LftDead Γ β ∧ (promise.WellFormed D Δ → Compat D p promise) ∧
      SharedSubtype D Δ Γ c current ∧ SharedSubtype D Δ Γ f future := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | resLoan α p c β f =>
      obtain ⟨a, b, rfl, rfl, h⟩ := h
      rcases h with h | ⟨hd, h⟩
      · exact ⟨a, p, c, b, f, .refl (by simp only [LftVar.monadLift_eq_ofOpt]), h.2⟩
      · obtain ⟨a', p', c', b', f', hp, hrest⟩ := LiveInitialLoan.extract h
        exact ⟨a', p', c', b', f',
          .resLoan (α := a) (β := b) (p := p) (current := c)
            (by simp only [LftVar.monadLift_eq_ofOpt]) hd hp, hrest⟩
  | mutLoan α c =>
      obtain ⟨a, rfl, hd⟩ := h.1
      obtain ⟨a', p, c', b, f, hp, hrest⟩ := LiveInitialLoan.extract h.2
      exact ⟨a', p, c', b, f,
        .mutLoan (α := a) (by simp only [LftVar.monadLift_eq_ofOpt]) hd hp, hrest⟩
  | shrLoan α c =>
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h.1
      obtain ⟨a', p, c', b, f, hp, hrest⟩ := LiveInitialLoan.extract (source := c) h.2
      exact ⟨a', p, c', b, f,
        .shrLoan (α := a) (by simp only [LftVar.monadLift_eq_ofOpt]) hp, hrest⟩
  | lit | var | tuple | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr
  | variants =>
      exact h.elim
termination_by sizeOf source

theorem SharedSubtype.resLoan_initial_projection
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {promise current future source : Ty}
    (h : SharedSubtype D Δ Γ source (.resLoan (some observer) promise current none future))
    (hD : D.WellFormed)
    (hl : LftLive Γ observer) :
    ∃ (α : Option Lifetime) (p c : Ty) (β : Option Lifetime) (f : Ty),
      InitialLoanPath Γ source (.resLoan α p c β f) ∧
      LftGe Γ α (some observer) ∧ LftDead Γ β ∧ (promise.WellFormed D Δ → Compat D p promise) ∧
      SharedSubtype D Δ Γ c current ∧ SharedSubtype D Δ Γ f future :=
  LiveInitialLoan.extract (LiveInitialLoan.backward h hD ⟨some observer, none, rfl, rfl,
    .inl ⟨fun hd => hd.not_live hl, .refl, (.emptyDead rfl), fun _ => .refl, .refl,
      .refl⟩⟩)

private theorem LiveInitialLoan.toShared
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {promise current future source : Ty}
    (h : LiveInitialLoan D Δ Γ observer promise current future source)
    (hw : source.WellFormed D Δ) (hwp : promise.WellFormed D Δ) :
    SharedSubtype D Δ Γ source (.resLoan (some observer) promise current none future) := by
  cases source with
  | symbolic => exact h.elim
  | ifThenElse s a b => exact h.elim
  | resLoan α p c β f =>
      obtain ⟨a, b, rfl, rfl, h⟩ := h
      rw [← LftVar.monadLift_eq_ofOpt a, ← LftVar.monadLift_eq_ofOpt b] at hw ⊢
      rcases h with h | ⟨hd, h⟩
      · exact .sharedResLoan rfl (α' := some observer) (β' := none) rfl rfl h.2.1 (.deadLe h.2.2.1)
          (h.2.2.2.1 hwp) h.2.2.2.2.1.of_empty_alpha h.2.2.2.2.2
      · exact SubtypeM.trans ((InitialLoanPath.resLoan rfl hd (.refl rfl)).toShared hw)
          (LiveInitialLoan.toShared h (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 hwp)
  | mutLoan α c =>
      obtain ⟨a, rfl, hd⟩ := h.1
      rw [← LftVar.monadLift_eq_ofOpt a] at hw ⊢
      exact .mutLoanDeadLeftOld rfl rfl (by decide) hd
        (LiveInitialLoan.toShared h.2 (Ty.WellFormed.mutLoan_iff.mp hw).1 hwp)
  | shrLoan α c =>
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp h.1
      rw [← LftVar.monadLift_eq_ofOpt a] at hw ⊢
      exact .sharedShrLoanLeftOld rfl rfl rfl
        (LiveInitialLoan.toShared (source := c) h.2 (Ty.WellFormed.shrLoan_iff.mp hw).1 hwp)
  | lit | var | tuple | box | mutBorrow | shrBorrow | resBorrow | adt | cons | bot | fnPtr
  | variants =>
      exact h.elim
termination_by sizeOf source

theorem SharedSubtype.resLoan_initial_lens
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {promise current future source : Ty}
    (hw : source.WellFormed D Δ) (hwp : promise.WellFormed D Δ) (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ source (.resLoan (some observer) promise current none future))
    (hD : D.WellFormed) :
    ∃ f, InitialLoanPath Γ source f ∧ SharedSubtype D Δ Γ f future ∧
      ∀ f', SharedSubtype D Δ Γ f f' →
        SharedSubtype D Δ Γ source (.resLoan (some observer) promise current none f') := by
  obtain ⟨α, p, c, β, f, hp, hα, hβ, hpromise, hcurrent, hfuture⟩ :=
    h.resLoan_initial_projection hD hl
  exact ⟨f, hp.trans (.resLoan rfl hβ (.refl rfl)), hfuture,
    fun f' hf => SubtypeM.trans (hp.toShared hw)
      (.sharedResLoan rfl (α' := some observer) (β' := none) rfl rfl hα (.deadLe hβ)
        (hpromise hwp) hcurrent.of_empty_alpha hf)⟩

theorem SharedSubtype.resLoan_initial_cases
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {observer : Lifetime}
    {α β : Option Lifetime} {p c f promise current future : Ty}
    (hw : (Ty.resLoan α p c β f).WellFormed D Δ) (hwp : promise.WellFormed D Δ)
    (hl : LftLive Γ observer)
    (h : SharedSubtype D Δ Γ (.resLoan α p c β f) (.resLoan (some observer) promise current none
        future))
    (hD : D.WellFormed) :
    (LftDead Γ β ∧ LftGe Γ α (some observer) ∧ Compat D p promise ∧
      SharedSubtype D Δ Γ c current ∧ SharedSubtype D Δ Γ f future) ∨
    (LftDead Γ β ∧ SharedSubtype D Δ Γ f (.resLoan (some observer) promise current none future)) := by
  have ho := LiveInitialLoan.backward h hD ⟨some observer, none, rfl, rfl,
    .inl ⟨fun hd => hd.not_live hl, .refl, (.emptyDead rfl), fun _ => .refl, .refl,
      .refl⟩⟩
  obtain ⟨a, b, ha, hb, ho⟩ := ho
  obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp ha
  obtain rfl := LftVar.monadLift_eq_ofOpt_iff.mp hb
  rcases ho with ho | ⟨hd, ho⟩
  · exact .inl ⟨ho.2.2.1, ho.2.1, ho.2.2.2.1 hwp, ho.2.2.2.2⟩
  · exact .inr ⟨hd, ho.toShared (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 hwp⟩

theorem SharedSubtype.resLoan_future_lens
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option LftVar} {promise current future source : Ty}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ)
    (hi : (Ty.resLoan α promise current none future).WellFormed D Δ)
    (hl : (Ty.resLoan α promise current none future).ValidLifetimes Γ)
    (h : SharedSubtype D Δ Γ source (.resLoan α promise current none future)) :
    ∃ f, InitialLoanPath Γ source f ∧ SharedSubtype D Δ Γ f future ∧
      ∀ f', SharedSubtype D Δ Γ f' future → SharedSubtype D Δ Γ f f' →
        SharedSubtype D Δ Γ source (.resLoan α promise current none f') := by
  have hh := Ty.WellFormed.resLoan_iff.mp hi
  rcases α with _ | α | b
  · refine ⟨source, .refl rfl,
      SubtypeM.trans h ((InitialLoanPath.resLoan (α := none) (β := none) rfl (.emptyDead rfl)
        (.refl rfl)).toShared hi), ?_⟩
    intro f' hf hs
    have hcomp := hf.toCompatRec_target hD hh.2.2.2.2.1.toL
    exact SubtypeM.trans (.sharedMutLoanRightOld rfl (α := none) rfl rfl (hs.mono (Ctx.Le.kill_self Γ
        none)))
      (.resLoanDeadRight (α := none) (β := none) rfl rfl (by decide) (.emptyDead rfl) hh.1
        ((hh.1.symm.trans hh.2.1).trans hcomp.symm))
  · obtain ⟨f, hp, hf, rebuild⟩ :=
      h.resLoan_initial_lens hw hh.2.2.1 (LftValid_some.mp (Ty.ValidLifetimes_resLoan.mp hl).1) hD
    exact ⟨f, hp, hf, fun f' _ hh => rebuild f' hh⟩
  · exact (LftVar.LC_nil_iff.mp hh.2.2.2.2.2.1 b rfl).elim

end BorrowCheck.BC

end

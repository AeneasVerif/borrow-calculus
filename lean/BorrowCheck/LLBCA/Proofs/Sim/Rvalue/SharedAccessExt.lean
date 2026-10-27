module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.BC.Proofs.ExtModes

@[expose] public section

/-! # Shared-access building blocks for extended subtyping

The BC premises of `SharedSubtypeVT` are extended subtyping judgements
`ext(Γ), ∅, m ⊢^∃ τ ≤ τ'` in a shared mode `m`. This file gives the counterparts,
for those premises, of the BC inversion lemmas of `SharedAccessHelpers`
(`access_usableMutLoan`, `mutLoan_source_inv`) and of `SharedReservedRoot`
(`SharedReservedAccess`). The mode is required to be *live*: a
`shared-exists(ρ^?)` mode whose `ρ^?` is dead would let the `-Exists` loan rules
reach a dead loan lifetime from a live one. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `m` is a shared mode whose lifetime, if any, is not dead in `Γ`. -/
def ExtModeLive (Γ : BC.LftCtx) (m : BC.ExtSubtypeMode) : Prop :=
  m.IsShared ∧ ∀ ρ, m = .sharedExists ρ → ¬ BC.LftDead Γ ρ

theorem ExtModeLive.sharedStrict (Γ : BC.LftCtx) : ExtModeLive Γ .sharedStrict :=
  ⟨BC.ExtSubtypeMode.isShared_sharedStrict, fun _ h => by cases h⟩

theorem ExtModeLive.strict {Γ : BC.LftCtx} {m : BC.ExtSubtypeMode} (h : ExtModeLive Γ m) :
    ExtModeLive Γ m.strict := by
  rw [h.1.strict_eq]
  exact ExtModeLive.sharedStrict Γ

/-- Proof-only classification of types whose accessible root is blocked (the
    counterpart of `sharedAccessBlockedAux`). Dead loan wrappers propagate the
    classification to their payload. -/
def extAccessBlocked (Γ : BC.LftCtx) (checkCurrent : Bool) : BC.Value → Prop
  | .resLoan α _ _ β f =>
      (if checkCurrent then BC.LftDead Γ (BC.LftVar.toFree? α) else True) ∧
        (BC.LftDead Γ (BC.LftVar.toFree? β) → extAccessBlocked Γ checkCurrent f)
  | .resBorrow _ _ β _ => BC.LftDead Γ (BC.LftVar.toFree? β)
  | .mutLoan α τ =>
      BC.LftDead Γ (BC.LftVar.toFree? α) → extAccessBlocked Γ checkCurrent τ
  | .shrLoan _ τ => extAccessBlocked Γ checkCurrent τ
  | .bot _ => True
  | .mutBorrow α _ _ => BC.LftDead Γ (BC.LftVar.toFree? α)
  | .shrBorrow α _ => BC.LftDead Γ (BC.LftVar.toFree? α)
  | _ => False

theorem extAccessBlocked_transport {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m) (checkCurrent : Bool)
    {τ σ : BC.Value} (h : BC.ExtSubtype D Δ (.ext Γ) ∅ m τ σ)
    (hb : extAccessBlocked Γ checkCurrent τ) : extAccessBlocked Γ checkCurrent σ := by
  revert hm hb
  generalize hΓx : (BC.ExtLftCtx.ext Γ) = Γx at h
  generalize (∅ : BC.LftSet) = Α at h
  have hseal : ∀ {Γy : BC.ExtLftCtx}, BC.ExtLftCtx.ext Γ = Γy → BC.ExtLftCtx.ext Γ = Γy.seal := by
    intro Γy he
    subst he
    exact (BC.ExtLftCtx.seal_ext Γ).symm
  have hkill : ∀ {Γy : BC.ExtLftCtx} {α : Option Lifetime}, BC.ExtLftCtx.ext Γ = Γy →
      BC.LftDead Γ α → BC.ExtLftCtx.ext Γ = Γy.seal.kill α := by
    intro Γy α he hd
    subst he
    rw [BC.ExtLftCtx.seal_ext, BC.ExtLftCtx.kill_ext, BC.LftCtx.kill_eq_of_dead hd]
  induction h using BC.ExtSubtype.recSV (motive_2 := fun _ _ _ _ _ _ => True) with
  | refl hv hw _ =>
      intro _ hb
      subst hv
      subst hw
      exact hb
  | literalValue hv _ =>
      intro _ hb
      subst hv
      simp only [extAccessBlocked] at hb
  | transRule _ _ ih₀₁ ih₁₂ =>
      intro hm hb
      exact ih₁₂ (hseal hΓx) hm (ih₀₁ (hseal hΓx) hm hb)
  | mutBorrow hv hw hge _ _ _ _ _ =>
      intro _ hb
      subst hv
      subst hw
      subst hΓx
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      exact hb.leDead hge
  | shrBorrow hv hw hge _ _ _ =>
      intro _ hb
      subst hv
      subst hw
      subst hΓx
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      exact hb.leDead hge
  | mutLoan hv hw hle _ _ ih =>
      intro hm hb
      subst hv
      subst hw
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      intro hd
      subst hΓx
      exact ih (hseal rfl) hm.strict (hb (hd.leDead hle))
  | resBorrow hv hw _ hge _ _ _ _ _ =>
      intro _ hb
      subst hv
      subst hw
      subst hΓx
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      exact hb.leDead hge
  | resBorrowActivate hv hw _ _ _ =>
      intro _ hb
      subst hv
      subst hw
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      exact hb
  | resBorrowRight hv hw _ =>
      intro _ hb
      subst hv
      subst hw
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      exact hb
  | resLoan hv hw hge hle _ _ _ _ _ _ ihf =>
      intro hm hb
      subst hv
      subst hw
      subst hΓx
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      cases checkCurrent with
      | false =>
          exact ⟨trivial, fun hd => ihf (hseal rfl) hm.strict (hb.2 (hd.leDead hle))⟩
      | true =>
          exact ⟨hb.1.leDead hge, fun hd => ihf (hseal rfl) hm.strict (hb.2 (hd.leDead hle))⟩
  | resLoanActivate hv hw _ _ _ _ _ =>
      intro _ hb
      subst hv
      subst hw
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      exact hb.2
  | resLoanDeadRight hv hw _ hd _ _ _ _ _ =>
      intro _ hb
      subst hv
      subst hw
      subst hΓx
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      cases checkCurrent with
      | false => exact ⟨trivial, hb⟩
      | true => exact ⟨hd, hb⟩
  | shrLoan hv hw _ _ _ ih =>
      intro hm hb
      subst hv
      subst hw
      simp only [extAccessBlocked] at hb ⊢
      subst hΓx
      exact ih (BC.ExtLftCtx.restrict_ext Γ _).symm hm hb
  | shrLoanSubsumed hv hw _ _ _ _ _ ih =>
      intro hm hb
      subst hv
      subst hw
      simp only [extAccessBlocked] at hb
      subst hΓx
      exact ih (BC.ExtLftCtx.restrict_ext Γ _).symm hm hb
  | box hv _ _ _ =>
      intro _ hb
      subst hv
      simp only [extAccessBlocked] at hb
  | bot _ hw _ _ _ =>
      intro _ _
      subst hw
      simp only [extAccessBlocked]
  | mutLoanDeadLeft hv hw _ hd _ ih =>
      intro hm hb
      subst hv
      subst hw
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb
      subst hΓx
      exact ih rfl hm.strict (hb hd)
  | shrLoanDeadLeft hv hw _ _ _ ih =>
      intro hm hb
      subst hv
      subst hw
      simp only [extAccessBlocked] at hb
      subst hΓx
      exact ih (BC.ExtLftCtx.restrict_ext Γ _).symm hm hb
  | mutLoanRight hv hw _ _ _ _ ih =>
      intro hm hb
      subst hv
      subst hw
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift]
      intro hd
      subst hΓx
      exact ih (hkill rfl hd) hm.strict hb
  | mutLoanSame hv hw _ _ ih =>
      intro hm hb
      subst hv
      subst hw
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift]
      intro _
      exact ih (hseal hΓx) hm.strict hb
  | shrLoanRight hv hw _ _ ih =>
      intro hm hb
      subst hv
      subst hw
      simp only [extAccessBlocked]
      subst hΓx
      exact ih (BC.ExtLftCtx.restrict_ext Γ _).symm hm hb
  | tuple hv _ _ _ _ _ _ =>
      intro _ hb
      subst hv
      simp only [extAccessBlocked] at hb
  | adt hv _ _ _ _ _ _ _ _ _ =>
      intro _ hb
      subst hv
      simp only [extAccessBlocked] at hb
  | cons hv _ _ _ _ _ _ _ _ =>
      intro _ hb
      subst hv
      simp only [extAccessBlocked] at hb
  | consAdt hv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro _ hb
      subst hv
      simp only [extAccessBlocked] at hb
  | adtStruct hv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro _ hb
      subst hv
      simp only [extAccessBlocked] at hb
  | fnPtr _ _ _ _ hv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro _ hb
      obtain ⟨_, _, _, rfl⟩ := BorrowCheck.BC.Value.eq_fnPtr_of_mapOptLifetimes hv
      simp only [extAccessBlocked] at hb
  | symbolicElim hv _ _ =>
      intro _ hb
      subst hv
      simp only [extAccessBlocked] at hb
  | symbolicSubtype hv _ _ _ _ =>
      intro _ hb
      subst hv
      simp only [extAccessBlocked] at hb
  | ifThenElse hv _ _ _ _ _ =>
      intro _ hb
      subst hv
      simp only [extAccessBlocked] at hb
  | sharedShrLoanLeft hv hw _ _ ih =>
      intro hm hb
      subst hv
      subst hw
      simp only [extAccessBlocked] at hb
      subst hΓx
      exact ih (BC.ExtLftCtx.restrict_ext Γ _).symm hm hb
  | sharedBot _ hw _ _ =>
      intro _ _
      subst hw
      simp only [extAccessBlocked]
  | sharedMutLoanRight hv hw _ _ _ ih =>
      intro _ hb
      subst hv
      subst hw
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift]
      intro hd
      subst hΓx
      exact ih (hkill rfl hd) (ExtModeLive.sharedStrict _) hb
  | sharedResLoan hv hw _ hge hle _ _ _ _ _ ihf =>
      intro _ hb
      subst hv
      subst hw
      subst hΓx
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      cases checkCurrent with
      | false =>
          exact ⟨trivial, fun hd =>
            ihf (hseal rfl) (ExtModeLive.sharedStrict _) (hb.2 (hd.leDead hle))⟩
      | true =>
          exact ⟨hb.1.leDead hge, fun hd =>
            ihf (hseal rfl) (ExtModeLive.sharedStrict _) (hb.2 (hd.leDead hle))⟩
  | sharedResLoanActivate hv hw _ _ _ _ _ =>
      intro _ hb
      subst hv
      subst hw
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      exact hb.2
  | mutBorrowExists hv hw _ hge _ _ _ _ =>
      intro _ hb
      subst hv
      subst hw
      subst hΓx
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      exact hb.leDead hge
  | sharedMutLoanExists hv hw hmρ hle _ _ _ =>
      intro hm _
      subst hv
      subst hw
      subst hΓx
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift]
      intro hd
      exact (hm.2 _ hmρ (hd.leDead hle)).elim
  | sharedResLoanExists hv hw hmρ hge hle _ _ _ _ _ ihf =>
      intro hm hb
      subst hv
      subst hw
      subst hΓx
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      cases checkCurrent with
      | false => exact ⟨trivial, fun hd => (hm.2 _ hmρ (hd.leDead hle)).elim⟩
      | true => exact ⟨hb.1.leDead hge, fun hd => (hm.2 _ hmρ (hd.leDead hle)).elim⟩
  | sharedResBorrowExists hv hw _ _ hge _ _ _ =>
      intro _ hb
      subst hv
      subst hw
      subst hΓx
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb ⊢
      exact hb.leDead hge
  | sharedAdtStructView hv _ _ _ _ _ _ _ _ _ _ =>
      intro _ hb
      subst hv
      simp only [extAccessBlocked] at hb
  | sharedConsAdtView hv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro _ hb
      subst hv
      simp only [extAccessBlocked] at hb
  | covariant _ _ => trivial
  | contravariant _ _ => trivial
  | invariant _ _ _ _ => trivial

/-- The counterpart of `BC.SharedSubtype.access_usableMutLoan` for an extended
    subtyping premise in a live shared mode. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.access_usableMutLoan {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    {β : Option Lifetime} {τ_view σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hnotDead : ¬ BC.LftDead Γ β)
    (hall : BC.Value.AllValidLifetimes Γ σ)
    (hshared : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) σ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    (P = [] ∧ τ = σ ∧ Pi = []) ∨
    ∃ (δ : Option BC.LftVar) (σ_inner : BC.Value)
      (Pi_inner : BC.PathElems),
      (σ = .shrLoan δ σ_inner ∨
        σ = .mutLoan δ σ_inner) ∧
      Pi = .loan :: Pi_inner ∧
      BC.Access Γ σ_inner P k τ Pi_inner ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) σ_inner := by
  have hb := extAccessBlocked_transport hm true hshared (by
    simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift]
    exact fun hd => (hnotDead hd).elim)
  cases hacc with
  | enterReservedLoan hv hl hk hp hi hs =>
      subst hv
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift] at hb
      exact (hl.not_dead (by simpa using hb.1)).elim
  | base hp ht hi => exact Or.inl ⟨hp, ht, hi⟩
  | derefBox hv hp hi hs | fieldTuple hv hg hp hi hs | fieldCons hv hg hp hi hs =>
      subst hv
      simp only [extAccessBlocked] at hb
  | derefMutBorrow hv hp hi ha hs =>
      subst hv
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hall
      simp only [extAccessBlocked] at hb
      exact (hb.not_live (by simpa using hall.1)).elim
  | derefSharedBorrow hv hp hi ha hs =>
      subst hv
      rw [BC.Value.AllValidLifetimes_shrBorrow] at hall
      simp only [extAccessBlocked] at hb
      exact (hb.not_live (by simpa using hall.1)).elim
  | enterMutableLoan hv hd hp hi hs =>
      subst hv
      subst hp
      exact Or.inr ⟨_, _, _, Or.inr rfl, hi, hs,
        hshared.trans_ext (.mutLoanDeadLeft rfl rfl hm.1.ne_fnptr hd
          (BC.ExtSubtype.refl_ext _))⟩
  | enterSharedLoan hv hk hp hi hs =>
      subst hv
      subst hp
      exact Or.inr ⟨_, _, _, Or.inl rfl, hi, hs,
        hshared.trans_ext (.sharedShrLoanLeft rfl rfl hm.1
          (by rw [BC.ExtLftCtx.restrict_ext]; exact BC.ExtSubtype.refl_ext _))⟩

/-- The counterpart of `BC.SharedSubtype.access_usableMutLoan_base` for an extended
    subtyping premise in a live shared mode. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.access_usableMutLoan_base {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    {β : Option Lifetime} {τ_view σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hnotDead : ¬ BC.LftDead Γ β)
    (hall : BC.Value.AllValidLifetimes Γ σ)
    (hshared : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) σ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    P = [] ∧ BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ := by
  rcases hshared.access_usableMutLoan hm hnotDead hall hacc with
    ⟨hP, hτ, hPi⟩ |
      ⟨δ, σ_inner, Pi_inner, hσ, hPi,
        haccInner, hinner⟩
  · subst τ
    exact ⟨hP, hshared⟩
  · have hallInner : BC.Value.AllValidLifetimes Γ σ_inner := by
      rcases hσ with hσ | hσ
      · rw [hσ, BC.Value.AllValidLifetimes_shrLoan] at hall
        exact hall.2
      · rw [hσ, BC.Value.AllValidLifetimes_mutLoan] at hall
        exact hall.2
    exact hinner.access_usableMutLoan_base hm
      hnotDead hallInner haccInner
termination_by sizeOf σ
decreasing_by
  all_goals
    remove_invImage_assumptions
    rcases hσ with hσ | hσ
    · subst hσ
      simp_wf
      omega
    · subst hσ
      simp_wf
      omega

/-- The counterpart of `BC.SharedSubtype.usableMutLoan_not_copy` for an extended
    subtyping premise in a live shared mode: the shared view of a mutable loan whose
    lifetime is not dead is never copyable. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.usableMutLoan_not_copy {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    {α : Option Lifetime} {τ σ σ' : BC.Value}
    (hnotDead : ¬ BC.LftDead Γ α)
    (hsub : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan α τ) σ)
    (hal : BC.Value.AllValidLifetimes Γ σ)
    (hcp : BC.Copy Δ.toBC σ σ') : False := by
  have hb := extAccessBlocked_transport hm true hsub (by
    simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift]
    exact fun hd => (hnotDead hd).elim)
  clear hsub hnotDead
  revert hb hal
  induction hcp with
  | lit hs ht =>
      subst hs
      exact fun _ hb => hb
  | var hs ht hc =>
      subst hs
      exact fun _ hb => hb
  | tuple hs ht hl hfields ih =>
      subst hs
      exact fun _ hb => hb
  | shrBorrow hs ht =>
      subst hs
      exact fun hal hb => by
        rw [BC.Value.AllValidLifetimes_shrBorrow] at hal
        simp only [extAccessBlocked] at hb
        exact hb.not_live (by simpa using hal.1)
  | shrLoan hs hc ih =>
      subst hs
      exact fun hal hb => by
        rw [BC.Value.AllValidLifetimes_shrLoan] at hal
        exact ih hal.2 hb
  | symbolic hs ht | ifThenElse hs ht hc₀ hc₁ ih₀ ih₁ =>
      subst hs
      exact fun _ hb => hb
  | fnPtr hs ht =>
      subst hs
      exact fun _ hb => hb

/-- The counterpart of `BC.SharedSubtype.mutLoan_source_inv` (head inversion at a
    mutable-loan source) for an extended subtyping premise in a live shared mode. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.mutLoan_source_inv {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    {β : Option Lifetime} {τ_view σ : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) σ) :
    (∃ β' σ', σ = .mutLoan β' σ' ∧
        (BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ_view σ' ∨
         (∀ b : Option Lifetime, β' = (b >>= fun x => pure (BC.LftVar.free x)) →
          BC.LftDead Γ b → BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) σ'))) ∨
    (∃ ρ σ', σ = .shrLoan ρ σ' ∧
        ∀ r : Option Lifetime, ρ = (r >>= fun x => pure (BC.LftVar.free x)) →
          BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) σ') ∨
    (∃ τ_b, σ = .bot τ_b) ∨
    (∃ α τ_p τ_c, σ = .mutBorrow α τ_p τ_c ∧ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨
    (∃ α τ', σ = .shrBorrow α τ' ∧ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨
    (BC.LftDead Γ β ∧ BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ_view σ) ∨
    (∃ α p c β f, σ = .resLoan α p c β f ∧ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨
    (∃ α p β f, σ = .resBorrow α p β f ∧ BC.LftDead Γ (BC.LftVar.toFree? β)) := by
  by_cases hd : BC.LftDead Γ β
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hd, ?_⟩)))))
    refine BC.ExtSubtype.trans_ext ?_ h
    exact .sharedMutLoanRight rfl rfl hm.1 (BC.ExtLftCtx.notForbidden_ext _ _)
      (by rw [BC.ExtLftCtx.seal_kill_ext]; exact BC.ExtSubtype.refl_ext _)
  · have hb := extAccessBlocked_transport hm true h (by
      simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift]
      exact fun hdead => (hd hdead).elim)
    cases σ with
    | resLoan α p c β f =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨α, p, c, β, f, rfl, hb.1⟩))))))
    | resBorrow α p β f =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨α, p, β, f, rfl, hb⟩))))))
    | mutLoan α τ =>
        refine Or.inl ⟨α, τ, rfl, Or.inr fun b hb hdα => ?_⟩
        subst hb
        exact h.trans_ext (.mutLoanDeadLeft rfl rfl hm.1.ne_fnptr hdα
          (BC.ExtSubtype.refl_ext _))
    | shrLoan α τ =>
        refine Or.inr (Or.inl ⟨α, τ, rfl, fun r hr => ?_⟩)
        subst hr
        exact h.trans_ext (.sharedShrLoanLeft rfl rfl hm.1
          (by rw [BC.ExtLftCtx.restrict_ext]; exact BC.ExtSubtype.refl_ext _))
    | bot τ => exact Or.inr (Or.inr (Or.inl ⟨τ, rfl⟩))
    | mutBorrow α tp tc =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨α, tp, tc, rfl, hb⟩)))
    | shrBorrow α τ =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, τ, rfl, hb⟩))))
    | lit | var | tuple | box | adt | cons | symbolic | ifThenElse | fnPtr =>
        simp only [extAccessBlocked] at hb

/-- The counterpart of `SharedReservedRoot` for the extended subtyping premises of a
    reserved view in the live shared mode `m`: the observed current type is related
    in `m`. -/
def ExtReservedRoot (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (m : BC.ExtSubtypeMode) (observe : Bool) (observer : Option Lifetime)
    (current : BC.Value) : BC.Value → Prop
  | .resLoan α _ c β f =>
      (BC.LftDead Γ (BC.LftVar.toFree? α) ∨
        (observe = true ∧ BC.ExtSubtype D Δ (.ext Γ) ∅ m current c ∧
          BC.LftLe Γ (BC.LftVar.toFree? α) observer)) ∧
        (BC.LftDead Γ (BC.LftVar.toFree? β) →
          ExtReservedRoot D Δ Γ m observe observer current f)
  | .resBorrow α _ β _ =>
      (¬ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨ BC.LftDead Γ (BC.LftVar.toFree? β)
  | .mutLoan α τ =>
      BC.LftDead Γ (BC.LftVar.toFree? α) → ExtReservedRoot D Δ Γ m observe observer current τ
  | .shrLoan _ τ => ExtReservedRoot D Δ Γ m observe observer current τ
  | .mutBorrow α _ _ | .shrBorrow α _ => BC.LftDead Γ (BC.LftVar.toFree? α)
  | .bot _ => True
  | _ => False

theorem ExtReservedRoot.transport {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    {observe : Bool} {observer : Option Lifetime}
    {current a b : BC.Value} (h : BC.ExtSubtype D Δ (.ext Γ) ∅ m a b)
    (ha : ExtReservedRoot D Δ Γ m observe observer current a) :
    ExtReservedRoot D Δ Γ m observe observer current b := by
  -- TODO(exadt-w3): induction on extended subtyping, as for
  -- `SharedReservedRoot.transport`. The observed current type is composed in `m`
  -- (ExtSubtype-Trans); the current premise of ExtSubtype-Shared-ReservedLoan is in
  -- `shared-strict` (lifted by `ExtSubtype.strict_to_shared`), that of
  -- ExtSubtype-Shared-ReservedLoan-Exists in `cross(Γ, m, α'^?)`, which needs
  -- `shared-exists(α'^?)` derivations to be `shared-exists(ρ^?)` derivations for
  -- `α'^? ≤ ρ^?` (mode lowering); the `-Exists` rules bound the target lifetimes below by
  -- the live `ρ^?` (`hm`).
  sorry

theorem ExtReservedRoot.resLoan {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    {α β : Option Lifetime} {p c f τ : BC.Value}
    (hb : ¬ BC.LftDead Γ β)
    (h : BC.ExtSubtype D Δ (.ext Γ) ∅ m (.resLoan α p c β f) τ) :
    ExtReservedRoot D Δ Γ m true α c τ :=
  ExtReservedRoot.transport hm h (by
    simp only [ExtReservedRoot, BC.LftVar.toFree?_monadLift]
    exact ⟨Or.inr ⟨trivial, BC.ExtSubtype.refl_ext _, BC.LftLe.refl rfl⟩,
      fun hd => (hb hd).elim⟩)

theorem ExtReservedRoot.resBorrow {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    {α β : Option Lifetime} {p f τ current : BC.Value}
    (ha : ¬ BC.LftDead Γ α)
    (h : BC.ExtSubtype D Δ (.ext Γ) ∅ m (.resBorrow α p β f) τ) :
    ExtReservedRoot D Δ Γ m false none current τ :=
  ExtReservedRoot.transport hm h (by
    simp only [ExtReservedRoot, BC.LftVar.toFree?_monadLift]
    exact Or.inl ha)

/-- A blocked/reserved view is never copyable (`SharedReservedRoot.copy`). -/
theorem ExtReservedRoot.copy {D : BC.DeclCtx} {Δ Δc : BC.TyVarCtx} {Γ : BC.LftCtx}
    {m : BC.ExtSubtypeMode} {observe : Bool} {observer : Option Lifetime}
    {current σ τ : BC.Value}
    (hr : ExtReservedRoot D Δ Γ m observe observer current σ)
    (hal : σ.AllValidLifetimes Γ) (hcp : BC.Copy Δc σ τ) : False := by
  induction hcp with
  | shrLoan hv hi ih =>
      subst hv
      rw [BC.Value.AllValidLifetimes_shrLoan] at hal
      exact ih hr hal.2
  | lit hv ho | var hv ho ht | tuple hv ho hn hi ih
  | symbolic hv ho | ifThenElse hv ho hi₀ hi₁ ih₀ ih₁ | fnPtr hv ho =>
      subst hv
      simp only [ExtReservedRoot] at hr
  | shrBorrow hv ho =>
      subst hv
      rw [BC.Value.AllValidLifetimes_shrBorrow] at hal
      simp only [ExtReservedRoot] at hr
      exact (hr.not_live (by simpa using hal.1)).elim

/-- A blocked/reserved view has only a base access, a transparent loan step,
    or the explicitly supported reserved-current step. -/
theorem ExtReservedRoot.accessSim {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    {observe : Bool} {observer : Option Lifetime}
    {current σ τ : BC.Value} {P : BC.Projs} {Pi : BC.PathElems}
    {k : BC.Capa} {n : Nat} (hr : ExtReservedRoot D Δ Γ m observe observer current σ)
    (hal : σ.AllValidLifetimes Γ) (hacc : AccessFuel Γ n σ P k τ Pi) :
    (P = [] ∧ τ = σ) ∨
    (∃ n' inner Q, n' < n ∧ AccessFuel Γ n' inner P k τ Q ∧ inner.AllValidLifetimes Γ ∧
      BC.ExtSubtype D Δ (.ext Γ) ∅ m σ inner) ∨
    (∃ n' inner Q, n' < n ∧ AccessFuel Γ n' inner P k τ Q ∧ inner.AllValidLifetimes Γ ∧
      observe = true ∧ BC.ExtSubtype D Δ (.ext Γ) ∅ m current inner ∧
        (k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
          ∃ γ, k = .deref γ ∧ BC.LftLe Γ (some γ) observer)) := by
  cases hacc with
  | base hp ht hi => exact Or.inl ⟨hp, ht⟩
  | enterMutableLoan hv hd hp hi hs =>
      subst hv; subst hp
      exact Or.inr (Or.inl ⟨_, _, _, Nat.lt_succ_self _, hs, hal.unfoldStep.2,
        .mutLoanDeadLeft rfl rfl hm.1.ne_fnptr hd (BC.ExtSubtype.refl_ext _)⟩)
  | enterSharedLoan hv hk hp hi hs =>
      subst hv; subst hp
      exact Or.inr (Or.inl ⟨_, _, _, Nat.lt_succ_self _, hs, hal.unfoldStep.2,
        .sharedShrLoanLeft rfl rfl hm.1
          (by rw [BC.ExtLftCtx.restrict_ext]; exact BC.ExtSubtype.refl_ext _)⟩)
  | enterReservedLoan hv hl hk hp hi hs =>
      subst hv; subst hp
      simp only [ExtReservedRoot, BC.LftVar.toFree?_monadLift] at hr
      rcases hr.1 with hd | ⟨ho, hc, hbound⟩
      · exact (hl.not_dead hd).elim
      · refine Or.inr (Or.inr ⟨_, _, _, Nat.lt_succ_self _, hs, hal.unfoldStep.2.2.2.1, ho, hc, ?_⟩)
        rcases hk with hk | hk | hk | ⟨γ, hk, hγ⟩
        · exact Or.inl hk
        · exact Or.inr (Or.inl hk)
        · exact Or.inr (Or.inr (Or.inl hk))
        · exact Or.inr (Or.inr (Or.inr ⟨γ, hk, BC.LftLe.trans hγ hbound⟩))
  | derefMutBorrow hv hp hi ha hs | derefSharedBorrow hv hp hi ha hs =>
      subst hv
      exact ((hr : BC.LftDead Γ (some _)).not_live
        (BC.LftLiveOptV_free.mp hal.unfoldStep.1)).elim
  | derefBox hv hp hi hs | fieldTuple hv hg hp hi hs | fieldCons hv hg hp hi hs =>
      subst hv
      simp only [ExtReservedRoot] at hr

/-- **Dereferencing a shared borrow in a shared view**: the loan's value, seen at the
    borrow's initial type `τ₀` in `shared-exists(α₀)` (`Env.WellFormedAndLive.sbToSl`),
    is seen at `τ'` in `shared-exists(β^?)` when the shared borrow type `&α₀ τ₀` is below
    `&β^? τ'` (the premise of SharedSubtype-SharedBorrow). -/
theorem SharedSubtypeVT.shrBorrow_deref {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γwf : LftCtx}
    {Αwf : BC.LftSet} {allowDead : Bool} {m : BC.ExtSubtypeMode} (hm : m.IsShared)
    (hD : D.WellFormed) {v : Value} {α₀ : Lifetime} {β : Option Lifetime}
    {τ₀ τ' : BC.Value} (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (hv : SharedSubtypeVT D Δ Γ (.sharedExists (some α₀)) v τ₀)
    (hs : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow (some α₀) τ₀) (.shrBorrow β τ')) :
    SharedSubtypeVT D Δ Γ (.sharedExists β) v τ' := by
  -- TODO(exadt-w3): the BC derivation is a chain of ExtSubtype-SharedBorrow steps
  -- `&γ_i τ_i ≤ &γ_(i+1) τ_(i+1)` (premises in `shared-exists(γ_(i+1))`, `γ_i ≥ γ_(i+1)`),
  -- possibly through dead mutable-loan wrappers; each step composes with the view by
  -- `SharedSubtypeVT.trans` once the view is lowered from `shared-exists(γ_i)` to
  -- `shared-exists(γ_(i+1))` (mode lowering of shared typing for a shorter lifetime).
  sorry

end BorrowCheck.LLBCA

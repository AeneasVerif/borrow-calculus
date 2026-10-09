module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.SkelRel

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Erasing a shared borrow (`Reorg-SharedBorrow`)

The node step replaces `SB ℓ τ` by `⊥ (shrBorrow erased τ)`, the bottom of its
layout. -/

/-- The node step of `Reorg-SharedBorrow`. -/
def SBStep (v v' : LLBC.Value) : Prop :=
  ∃ ℓ τ, v = .shrBorrow ℓ τ ∧ v' = .bot (.shrBorrow LLBC.erasedLifetime τ)

theorem SBStep.nodeStep (D : BC.DeclCtx) : NodeStep D SBStep where
  childPath := by
    rintro v v' ⟨ℓ, τ, rfl, rfl⟩ i
    cases i with
    | zero => rfl
    | succ i => rfl
  layout := by
    rintro v v' ⟨ℓ, τ, rfl, rfl⟩ _ τ₀ hτ₀
    exact ⟨τ₀, by simpa [LLBC.Value.layout] using hτ₀, .refl rfl⟩
  localLayout := by
    rintro v v' ⟨ℓ, τ, rfl, rfl⟩ _ _
    trivial
  loan := by
    rintro v v' ⟨ℓ, τ, rfl, rfl⟩
    rfl
  exclusive := by
    rintro v v' ⟨ℓ, τ, rfl, rfl⟩
    rfl
  exclusiveLoan := by
    rintro v v' ⟨ℓ, τ, rfl, rfl⟩
    rfl
  currentId := by
    rintro v v' ⟨ℓ, τ, rfl, rfl⟩
    rfl
  hasField := by
    rintro v v' ⟨ℓ, τ, rfl, rfl⟩ i
    exact ⟨not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h),
      not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)⟩
  transparentLoan := by
    rintro v v' ⟨ℓ, τ, rfl, rfl⟩
    exact iff_of_false
      (not_transparentLoan_of (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ _ h => by cases h))
      (not_transparentLoan_of (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ _ h => by cases h))
  concrete := by
    rintro v v' ⟨ℓ, τ, rfl, rfl⟩ _
    trivial
  notPinned := by
    rintro v v' ⟨ℓ, τ, rfl, rfl⟩
    exact ⟨id, id⟩
  notShrBorrow := by
    rintro v v' ⟨ℓ, τ, rfl, rfl⟩ ℓ' τ' h
    cases h

/-- `v'` is `v` with some shared borrows erased. -/
abbrev SBErase : LLBC.Value → LLBC.Value → Prop := Skel SBStep NoJump

theorem SBStep.not_resLoan {ℓ : LLBC.LoanId} {w v' : LLBC.Value} {τ : BC.Value}
    (h : SBStep (.resLoan ℓ w τ) v') : False := by
  obtain ⟨_, _, h, _⟩ := h
  cases h

theorem SBStep.not_cyclicResLoan {ℓ : LLBC.LoanId} {w v' : LLBC.Value} {τ : BC.Value}
    (h : SBStep (.cyclicResLoan ℓ τ w) v') : False := by
  obtain ⟨_, _, h, _⟩ := h
  cases h

theorem SBStep.not_resBorrow {ℓ : LLBC.LoanId} {v' : LLBC.Value} {τ : BC.Value}
    (h : SBStep (.resBorrow ℓ τ) v') : False := by
  obtain ⟨_, _, h, _⟩ := h
  cases h

theorem SBStep.not_cyclicResBorrow {ℓ : LLBC.LoanId} {v' : LLBC.Value} {τ : BC.Value}
    (h : SBStep (.cyclicResBorrow ℓ τ) v') : False := by
  obtain ⟨_, _, h, _⟩ := h
  cases h

theorem SBErase.linked {D : BC.DeclCtx} {v_l v'_l v_b v'_b : LLBC.Value}
    (hl : SBErase v_l v'_l) (hb : SBErase v_b v'_b) (h : Linked D v_l v_b) :
    Linked D v'_l v'_b := by
  have hns := SBStep.nodeStep D
  cases h with
  | mutLoan hvl hvb hc =>
      subst hvl hvb
      rcases hb.mutBorrow_fwd hns with ⟨w', hb', hw⟩ | hJ
      · rcases hl.mutLoan_fwd hns with hl' | hJ
        · exact .mutLoan hl' hb' (hw.compatible hns hc)
        · exact hJ.elim
      · exact hJ.elim
  | cyclicMutLoan hvl hvb hc =>
      subst hvl hvb
      rcases hb.cyclicMutBorrow_fwd hns with ⟨w', hb', hw⟩ | hJ
      · rcases hl.cyclicMutLoan_fwd hns with hl' | hJ
        · exact .cyclicMutLoan hl' hb' (hw.compatible hns hc)
        · exact hJ.elim
      · exact hJ.elim
  | resLoan hvl hvb hτ hc =>
      subst hvl hvb
      rcases hl.resLoan_fwd with ⟨w', hl', hw⟩ | ⟨hN, _⟩ | hJ
      · rcases hb.resBorrow_fwd with hb' | ⟨hN, _⟩ | hJ
        · exact .resLoan hl' hb' hτ (hw.compatible hns hc)
        · exact hN.not_resBorrow.elim
        · exact hJ.elim
      · exact hN.not_resLoan.elim
      · exact hJ.elim
  | cyclicResLoan hvl hvb hτ hc =>
      subst hvl hvb
      rcases hl.cyclicResLoan_fwd with ⟨w', hl', hw⟩ | ⟨hN, _⟩ | hJ
      · rcases hb.cyclicResBorrow_fwd with hb' | ⟨hN, _⟩ | hJ
        · exact .cyclicResLoan hl' hb' hτ (hw.compatible hns hc)
        · exact hN.not_cyclicResBorrow.elim
        · exact hJ.elim
      · exact hN.not_cyclicResLoan.elim
      · exact hJ.elim

/-- Rebuilding the relation at an erased shared borrow: `Rel-SharedBorrow`
    becomes `Rel-Bottom`. -/
theorem SBErase.relNode {D : BC.DeclCtx} {H : Heap} {σ : IdSubst} {Ω Ω' : LLBC.Env}
    {Side : LLBC.Value → Prop} {n : Nat} {π : Path} {v_l : Value} {X X' : LLBC.Value}
    (hnc : NodeCase SBStep NoJump X X')
    (h : RelF (SkelM D H Ω' σ SBStep NoJump Side) (SkelMS D H Ω' σ SBStep NoJump Side)
      D H Ω σ n π v_l X) :
    Rel D H Ω' σ n π v_l X' := by
  obtain ⟨⟨ℓ, τ, hX, hX'⟩, _⟩ := hnc
  subst hX hX'
  cases h with
  | zero hm => exact .zero hm
  | shrBorrow hm _ hr _ _ hc =>
      cases hr
      obtain ⟨τ₁, τ₂, h₁, h₂, hcomp⟩ := hc
      simp only [LLBC.Value.layout, Option.some.injEq] at h₂
      subst h₂
      refine .bottom hm rfl ⟨τ₁, h₁, hcomp⟩ ⟨τ₁, _, h₁, ?_, hcomp⟩
      simp [LLBC.Value.layout]
  | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
  | mutBorrow _ _ hr | resLoan _ hr | resBorrow _ _ hr | cyclicMutLoan _ hr
  | cyclicMutBorrow _ hr | cyclicResLoan _ hr | cyclicResBorrow _ _ hr | box _ _ hr =>
      cases hr

theorem EnvWrite.sbErase {Ω Ω' : LLBC.Env} {ρ : LLBC.Path} {ℓ : LLBC.LoanId}
    {τ : BC.Value} (hr : LLBC.EnvRead Ω ρ (.shrBorrow ℓ τ))
    (hw : LLBC.EnvWrite Ω ρ (.bot (.shrBorrow LLBC.erasedLifetime τ)) Ω') :
    EnvSkel SBStep NoJump Ω Ω' :=
  EnvWrite.skel hr hw (.node ⟨ℓ, τ, rfl, rfl⟩ rfl (fun i hi => by simp [children] at hi))

/-- `Reorg-SharedBorrow` preserves the simulation invariant. -/
theorem sim_sbErase {D : BC.DeclCtx} {S : State} {Ω Ω' : LLBC.Env}
    (hΩ : EnvSkel SBStep NoJump Ω Ω')
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω) :
    EnvInv D Ω' ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω' σ ∧
      ∀ n, EnvRel D S.heap Ω' σ n S.env Ω' := by
  obtain ⟨henv, hclosed, σ, hsep, hrel⟩ := hinv
  have hns := SBStep.nodeStep D
  have hside : ∀ ρ v, LLBC.EnvRead Ω' ρ v → (fun _ => True) v := fun _ _ _ => trivial
  refine ⟨henv.skel hns (fun _ => True) hΩ hside
      (fun hl hb _ _ hlink => SBErase.linked hl hb hlink),
    hclosed, σ, hsep.skel hns hΩ, fun n => ?_⟩
  refine EnvRel.skel (fun h => Rel.skel hns hΩ hside (fun hnc _ => hnc.1.not_resLoan)
    (fun hnc _ => hnc.1.not_cyclicResLoan) (fun hnc _ hf => SBErase.relNode hnc hf) h)
    (hrel n) _ hΩ (fun _ _ _ _ _ _ => trivial)

end BorrowCheck.PL.Sim

end

/-
  BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.MutBorrowComponents — the components of a
  shared view of a cyclic reserved borrow at a mutable-borrow type.

  Lean-only restatement (approved, session 59) of `crb_components` / `cyclicBorrow_live_currentSim`,
  whose `shared-strict` / plain conclusions are false for SharedSubtype-CyclicReservedBorrow-Exists
  (compatible promises, content through a `Pin` in `m`, Session 58 counterexample). The
  mutable-borrow counterpart is the bounded `SharedSubtypeVTB.mutBorrow_spine_content`
  (`Typing/MutBorrowContentB.lean`; the unbounded version, whose SharedSubtype-Lower case lacked
  the saturation of the inner mode, was removed in session 60 when its caller went away).

  The BC steps absorbed by SharedSubtype-Exists-Subsume towards a mutable-borrow spine are chains
  of mutable/reserved-borrow core steps (`BC.ExtSubtype.mutBorrowCore_chain`).

  Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSpineInversion
public import BorrowCheck.LLBCA.Proofs.LftCtx
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

/-! ### Cyclic reserved borrows

The view of a cyclic reserved borrow `CRB(ℓ, Α_c, β₀, β^?, τ_(f,0), τ_f, τ_p, τ⃗_s)` at a
mutable-borrow spine relates the borrow's current view `τ_p` to the content of the spine's core
by a chain of extended steps (`CrbContentChain`) in `shared-strict` or (in `shared-exists`) in
some `shared-exists(x^?)` with `Γ ⊢ x^? ≤ β₀`: the content steps of the core chain are in
`cross(Γ, m, b^?)`, and BC steps in decreasing modes do not compose into one derivation (the
`-View` rules change their target with the mode lifetime). -/

/-- Lean-only: the modes of the content steps of a cyclic reserved borrow of lifetime `β₀` seen
    in `m`. Proof-only. -/
def CrbStepMode (Γ : BC.LftCtx) (m : BC.ExtSubtypeMode) (β₀ : Lifetime)
    (M : BC.ExtSubtypeMode) : Prop :=
  M = .sharedStrict ∨ ((∃ ρ, m = .sharedExists ρ) ∧ ∃ x, M = .sharedExists x ∧ LftLe Γ x (some β₀))

/-- Lean-only: a chain of extended steps in the modes `CrbStepMode`. Proof-only. -/
def CrbContentChain (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : BC.ExtSubtypeMode)
    (β₀ : Lifetime) : BC.Value → BC.Value → Prop :=
  Relation.ReflTransGen fun a b =>
    ∃ M, CrbStepMode Γ m β₀ M ∧ BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ M a b

/-- Lean-only: the components of a view in `m` of a cyclic reserved borrow of lifetime `β₀`,
    stored future `future₀` and current view `p`, at a mutable-borrow core `&b^? mut (pr | c)`:
    `β₀ ≥ b^?`, the promise `pr` below `future₀` in `shared-strict` or (in `shared-exists`)
    compatible with it, and a content chain from `p` to `c`. Proof-only. -/
def CrbComponents (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : BC.ExtSubtypeMode)
    (β₀ : Lifetime) (future₀ p : BC.Value) (b : Option Lifetime) (pr c : BC.Value) : Prop :=
  LftGe Γ (some β₀) b ∧
    (BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict pr future₀ ∨
      ((∃ ρ, m = .sharedExists ρ) ∧ BC.Compat D future₀ pr)) ∧
    CrbContentChain D Δ Γ m β₀ p c

/-- Lean-only: `CrbComponents` at a mutable- or reserved-borrow core. Proof-only. -/
def CrbCoreComponents (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : BC.ExtSubtypeMode)
    (β₀ : Lifetime) (future₀ p : BC.Value) (K : BC.Value) : Prop :=
  (∃ (b : Option Lifetime) (pr c : BC.Value), K = .mutBorrow b pr c ∧
      CrbComponents D Δ Γ m β₀ future₀ p b pr c) ∨
    ∃ (a b : Option Lifetime) (c f : BC.Value), K = .resBorrow a c b f ∧
      CrbComponents D Δ Γ m β₀ future₀ p b f c

section Crb

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {β₀ : Lifetime}
  {future₀ p : BC.Value}

private theorem crb_promise (hD : D.WellFormed) (hwf : future₀.WellFormed D Δ.toBC)
    {pr pr' : BC.Value}
    (hpr : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict pr future₀ ∨
      ((∃ ρ, m = .sharedExists ρ) ∧ BC.Compat D future₀ pr))
    (hp : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict pr' pr) :
    BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict pr' future₀ ∨
      ((∃ ρ, m = .sharedExists ρ) ∧ BC.Compat D future₀ pr') := by
  rcases hpr with hpr | ⟨hex, hpr⟩
  · exact .inl (BC.ExtSubtype.trans_ext hp hpr)
  · have hpw : pr.WellFormed D Δ.toBC := ((hpr.wfLayout_fwd hD hwf.toLayout)).toWF
    exact .inr ⟨hex, .trans hpr (.symm (hp.toCompatRec_target hD hpw.toL
      (hpw.toLayout.closed _)))⟩

private theorem crb_compat (hD : D.WellFormed) (hwf : future₀.WellFormed D Δ.toBC)
    {ρ : Option Lifetime} (hmρ : m = .sharedExists ρ) {pr pr' : BC.Value}
    (hpr : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict pr future₀ ∨
      ((∃ ρ, m = .sharedExists ρ) ∧ BC.Compat D future₀ pr))
    (hp : BC.Compat D pr pr') :
    (∃ ρ, m = .sharedExists ρ) ∧ BC.Compat D future₀ pr' := by
  refine ⟨⟨ρ, hmρ⟩, ?_⟩
  rcases hpr with hpr | ⟨-, hpr⟩
  · exact .trans (.symm (hpr.toCompatRec_target hD hwf.toL (hwf.toLayout.closed _))) hp
  · exact .trans hpr hp

private theorem crb_cross {ρ b : Option Lifetime} (hmρ : m = .sharedExists ρ)
    (hb : LftLe Γ b (some β₀)) : CrbStepMode Γ m β₀ (BC.ExtSubtypeMode.cross Γ m b) := by
  subst hmρ
  by_cases h₁ : LftLe Γ ρ b
  · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b = .sharedExists ρ := by
      simp [BC.ExtSubtypeMode.cross, h₁]
    rw [hx]
    exact .inr ⟨⟨ρ, rfl⟩, ρ, rfl, LftLe.trans h₁ hb⟩
  · by_cases h₂ : LftLe Γ b ρ
    · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b = .sharedExists b := by
        simp [BC.ExtSubtypeMode.cross, h₁, h₂]
      rw [hx]
      exact .inr ⟨⟨ρ, rfl⟩, b, rfl, hb⟩
    · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b = .sharedStrict := by
        simp [BC.ExtSubtypeMode.cross, h₁, h₂]
      rw [hx]
      exact .inl rfl

private theorem crb_step (hD : D.WellFormed) (hwf : future₀.WellFormed D Δ.toBC)
    {a b : BC.Value} (hs : BC.MutBorrowCoreStep D Δ.toBC Γ m a b)
    (ha : CrbCoreComponents D Δ Γ m β₀ future₀ p a) :
    CrbCoreComponents D Δ Γ m β₀ future₀ p b := by
  cases hs with
  | mutBorrow ha' hb' hge hp hc =>
      subst ha' hb'
      rcases ha with ⟨b₁, p₁, c₁, he, hge₀, hpr, hch⟩ | ⟨_, _, _, _, he, _⟩
      · injection he with h₁ h₂ h₃
        rw [BC.LftVar.monadLift_inj] at h₁
        subst h₁ h₂ h₃
        exact .inl ⟨_, _, _, rfl, LftLe.trans hge hge₀, crb_promise hD hwf hpr hp,
          hch.tail ⟨_, .inl rfl, hc⟩⟩
      · cases he
  | mutBorrowExists ha' hb' hmρ hge hp hc =>
      subst ha' hb'
      rcases ha with ⟨b₁, p₁, c₁, he, hge₀, hpr, hch⟩ | ⟨_, _, _, _, he, _⟩
      · injection he with h₁ h₂ h₃
        rw [BC.LftVar.monadLift_inj] at h₁
        subst h₁ h₂ h₃
        have hge' := LftLe.trans hge hge₀
        exact .inl ⟨_, _, _, rfl, hge', .inr (crb_compat hD hwf hmρ hpr hp),
          hch.tail ⟨_, crb_cross hmρ hge', hc⟩⟩
      · cases he
  | resBorrow ha' hb' _ hge hp hf =>
      subst ha' hb'
      rcases ha with ⟨_, _, _, he, _⟩ | ⟨a₁, b₁, c₁, f₁, he, hge₀, hpr, hch⟩
      · cases he
      · injection he with h₁ h₂ h₃ h₄
        rw [BC.LftVar.monadLift_inj] at h₃
        subst h₂ h₃ h₄
        exact .inr ⟨_, _, _, _, rfl, LftLe.trans hge hge₀, crb_promise hD hwf hpr hf,
          hch.tail ⟨_, .inl rfl, hp⟩⟩
  | resBorrowActivate ha' hb' _ =>
      subst ha' hb'
      rcases ha with ⟨_, _, _, he, _⟩ | ⟨a₁, b₁, c₁, f₁, he, hC⟩
      · cases he
      · injection he with h₁ h₂ h₃ h₄
        rw [BC.LftVar.monadLift_inj] at h₃
        subst h₂ h₃ h₄
        exact .inl ⟨_, _, _, rfl, hC⟩
  | resBorrowRight ha' hb' =>
      subst ha' hb'
      rcases ha with ⟨b₁, p₁, c₁, he, hC⟩ | ⟨_, _, _, _, he, _⟩
      · injection he with h₁ h₂ h₃
        rw [BC.LftVar.monadLift_inj] at h₁
        subst h₁ h₂ h₃
        exact .inr ⟨_, _, _, _, rfl, hC⟩
      · cases he

theorem CrbCoreComponents.chain (hD : D.WellFormed) (hwf : future₀.WellFormed D Δ.toBC)
    {a b : BC.Value} (hs : BC.MutBorrowCoreChain D Δ.toBC Γ m a b)
    (ha : CrbCoreComponents D Δ Γ m β₀ future₀ p a) :
    CrbCoreComponents D Δ Γ m β₀ future₀ p b := by
  induction hs with
  | refl => exact ha
  | tail _ hs ih => exact crb_step hD hwf hs ih

/-- A content chain in a mode is one in any mode that is `shared-exists` when it is. -/
theorem CrbContentChain.mono {m' : BC.ExtSubtypeMode}
    (hex : ∀ ρ, m = .sharedExists ρ → ∃ ρ', m' = .sharedExists ρ') {a c : BC.Value}
    (h : CrbContentChain D Δ Γ m β₀ a c) : CrbContentChain D Δ Γ m' β₀ a c := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih =>
      obtain ⟨M, hM, hs⟩ := hst
      refine ih.tail ⟨M, ?_, hs⟩
      rcases hM with hM | ⟨⟨ρ, hρ⟩, hx⟩
      · exact .inl hM
      · exact .inr ⟨hex ρ hρ, hx⟩

/-- Components in a mode are components in any mode that is `shared-exists` when it is. -/
theorem CrbCoreComponents.mono {m' : BC.ExtSubtypeMode}
    (hex : ∀ ρ, m = .sharedExists ρ → ∃ ρ', m' = .sharedExists ρ') {K : BC.Value}
    (h : CrbCoreComponents D Δ Γ m β₀ future₀ p K) :
    CrbCoreComponents D Δ Γ m' β₀ future₀ p K := by
  have conv : ∀ {b : Option Lifetime} {pr c : BC.Value},
      CrbComponents D Δ Γ m β₀ future₀ p b pr c → CrbComponents D Δ Γ m' β₀ future₀ p b pr c := by
    intro b pr c ⟨hge, hpr, hch⟩
    refine ⟨hge, ?_, ?_⟩
    · rcases hpr with hpr | ⟨⟨ρ, hρ⟩, hpr⟩
      · exact .inl hpr
      · exact .inr ⟨hex ρ hρ, hpr⟩
    · exact hch.mono hex
  rcases h with ⟨b, pr, c, rfl, hC⟩ | ⟨a, b, c, f, rfl, hC⟩
  · exact .inl ⟨b, pr, c, rfl, conv hC⟩
  · exact .inr ⟨a, b, c, f, rfl, conv hC⟩

end Crb

/-- **Components of a shared view of a cyclic reserved borrow at a mutable-borrow spine**
    (Lean-only restatement of `crb_components` and `cyclicBorrow_live_currentSim`, generalised to
    spine targets): in a shared mode whose `shared-exists` lifetime is live, the view of
    `CRB(ℓ, Α_c, β₀, β^?, τ_(f,0), τ_f, τ_p, τ⃗_s)` at a mutable-borrow spine has the components
    `CrbCoreComponents` at the core of the spine. -/
theorem SharedSubtypeVT.cyclicResBorrow_spine_components {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) :
    ∀ {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ m v τ →
      ∀ {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
        {future₀ future p : BC.Value} {ts : List BC.Value} {Α : BC.LftSet} {allow : Bool},
        v = .cyclicResBorrow ℓ Α_c β₀ β future₀ future p ts →
        v.WellFormed D Δ Γ Α allow →
        m.IsShared → (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ ρ) → τ.MutBorrowSpine Γ →
        CrbCoreComponents D Δ Γ m β₀ future₀ p τ.shrCore := by
  intro Γ m v τ h
  induction h with
  | cyclicResBorrow hv ht hge hmem hc hs =>
      intro ℓ Α_c β₀ β future₀ future p ts Α allow hv₀ hw hm _ _
      subst hv₀ ht
      cases hv
      rw [hm.strict_eq] at hc hs
      refine .inl ⟨_, _, _, rfl, hge, .inl hc, ?_⟩
      exact (Relation.ReflTransGen.single ⟨_, .inl rfl,
        BC.ExtSubtype.shared_change_alpha BC.ExtSubtypeMode.isShared_sharedStrict
          (BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict
            (hw.2.2.2.2.1.mem_subtype hmem)) ∅⟩).tail ⟨_, .inl rfl, hs⟩
  | cyclicResBorrowExists hv ht hmρ hge hmem hc hpin =>
      intro ℓ Α_c β₀ β future₀ future p ts Α allow hv₀ hw hm hρ _
      -- TODO(exadt-w4): SharedSubtype-CyclicReservedBorrow-Exists: the content is related to the
      -- target by a `Pin` in `m` (steps in alias contexts binding some `X`, modes `m` or a longer
      -- `shared-exists(μ)`); needs the inversion of a pinned chain at mutable-borrow heads (the
      -- `Pin` counterpart of `BC.ExtSubtype.mutBorrowCore_chain`, whose contexts are not plain)
      -- and a content chain allowing alias contexts.
      sorry
  | existsSubsume _ _ hs ih =>
      intro ℓ Α_c β₀ β future₀ future p ts Α allow hv₀ hw hm hρ hsp
      subst hv₀
      obtain ⟨hsp₁, hch⟩ := hs.mutBorrowCore_chain ⟨rfl, rfl⟩ hρ hm hsp
      have hwf : future₀.WellFormed D Δ.toBC := hw.2.2.2.1.wf_fwd hD hw.2.2.2.2.2.1
      exact CrbCoreComponents.chain hD hwf hch (ih rfl hw hm hρ hsp₁)
  | lower hm' hle _ ih =>
      intro ℓ Α_c β₀ β future₀ future p ts Α allow hv₀ hw _ hρ hsp
      exact (ih hv₀ hw (BC.ExtSubtypeMode.isShared_sharedExists _)
        (fun _ h hd => by
          cases h
          exact hρ _ hm' (hd.leDead hle)) hsp).mono (fun _ _ => ⟨_, hm'⟩)
  | mutLoanRight hτ _ ih =>
      intro ℓ Α_c β₀ β future₀ future p ts Α allow hv₀ hw hm _ hsp
      subst hτ
      simp only [BC.Value.MutBorrowSpine, BC.LftVar.toFree?_monadLift] at hsp
      rw [LftCtx.kill_eq_of_dead hsp.1] at ih
      exact (ih hv₀ hw BC.ExtSubtypeMode.isShared_sharedStrict (fun _ h => by cases h)
        hsp.2).mono (fun _ h => by cases h)
  | shrLoanRight hτ _ ih =>
      intro ℓ Α_c β₀ β future₀ future p ts Α allow hv₀ hw hm hρ hsp
      subst hτ
      exact ih hv₀ hw hm hρ hsp
  | resLoanDeadRight hτ _ _ _ _ ih =>
      intro ℓ Α_c β₀ β future₀ future p ts Α allow hv₀ hw hm hρ hsp
      subst hτ
      exact ih hv₀ hw hm hρ hsp
  | resBorrowRight hτ _ ih =>
      intro ℓ Α_c β₀ β future₀ future p ts Α allow hv₀ hw hm hρ _
      subst hτ
      rcases ih hv₀ hw hm hρ trivial with ⟨b, pr, c, he, hC⟩ | ⟨_, _, _, _, he, _⟩
      · injection he with h₁ h₂ h₃
        rw [BC.LftVar.monadLift_inj] at h₁
        subst h₁ h₂ h₃
        exact .inr ⟨_, _, _, _, rfl, hC⟩
      · cases he
  | bot hτ _ =>
      intro ℓ Α_c β₀ β future₀ future p ts Α allow _ _ _ _ hsp
      subst hτ
      exact hsp.elim
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv
  | mutLoan hv | mutLoanExists hv | virtualMutLoan hv | virtualMutLoanExists hv
  | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv | virtualMutLoanSkip hv
  | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv | resBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv
  | resLoanExists hv | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv
  | activatedResLoanSkip hv | box hv | tuple hv | botBot hv | botEnter hv | shrLoanLeft hv
  | adt hv | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | fnPtr hv | ghost hv =>
      intro ℓ Α_c β₀ β future₀ future p ts Α allow hv₀
      subst hv₀
      cases hv

end BorrowCheck.LLBCA

end

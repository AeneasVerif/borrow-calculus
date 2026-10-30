/-
  BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.MutBorrowComponents — the components of a
  shared view of a mutable borrow at a mutable-borrow type.

  Lean-only restatement (approved, session 59) of `SharedSubtypeVT.mutBorrow_components`, whose
  conclusion (promise and child in `shared-strict`) is false for views by
  SharedSubtype-MutableBorrow-Exists: that rule only asks the promises to be compatible, and the
  child is seen in `cross(Γ, m, γ^?)`, which may stay `shared-exists(ρ^?)` while the target content
  mode `cross(Γ, m, β^?)` is `shared-strict` (configuration `ρ ≤ γ`, `β ≤ γ`, `β ∦ ρ`). Here the
  promise is below the stored promise in `shared-strict` or (in `shared-exists`) compatible with
  it, and the child is seen at the target content in a range of modes (`MutBorrowChildMode`).

  The BC steps absorbed by SharedSubtype-Exists-Subsume towards a mutable-borrow spine are chains
  of mutable/reserved-borrow core steps (`BC.ExtSubtype.mutBorrowCore_chain`); the child view is
  carried along the chain, lowered to each content mode (SharedSubtype-Lower) and composed with
  each content step (SharedSubtype-Exists-Subsume, or `SharedSubtypeVT.trans` in `shared-strict`).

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

/-- Lean-only: the modes in which the child of a mutable borrow of initial lifetime `α₀`, seen in
    `m` at a mutable-borrow core of lifetime `b^?`, is seen at the core's content: `strict(m)`, or
    (when `m = shared-exists(ρ^?)`) some `shared-exists(x^?)` with `Γ ⊢ x^? ≤ α₀` and
    `Γ ⊢ ρ^? ≤ x^?` or `Γ ⊢ b^? ≤ x^?`. Proof-only. -/
def MutBorrowChildMode (Γ : BC.LftCtx) (m : BC.ExtSubtypeMode) (α₀ : Lifetime)
    (b : Option Lifetime) (M : BC.ExtSubtypeMode) : Prop :=
  M = m.strict ∨ ∃ ρ x, m = .sharedExists ρ ∧ M = .sharedExists x ∧ LftLe Γ x (some α₀) ∧
    (LftLe Γ ρ x ∨ LftLe Γ b x)

/-- Lean-only: the components of a view in `m` of a mutable borrow of initial lifetime `α₀`,
    stored promise `promise₀` and child `child`, at a mutable-borrow core `&b^? mut (p | c)`:
    `α₀ ≥ b^?`, the promise below `promise₀` in `shared-strict` or (in `shared-exists`)
    compatible with it, and the child below `c` in a mode of `MutBorrowChildMode`. Proof-only. -/
def MutBorrowComponents (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (m : BC.ExtSubtypeMode)
    (α₀ : Lifetime) (promise₀ : BC.Value) (child : Value) (b : Option Lifetime)
    (p c : BC.Value) : Prop :=
  LftGe Γ (some α₀) b ∧
    (BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict p promise₀ ∨
      ((∃ ρ, m = .sharedExists ρ) ∧ BC.Compat D promise₀ p)) ∧
    ∃ M, MutBorrowChildMode Γ m α₀ b M ∧ SharedSubtypeVT D Δ Γ M child c

/-- Lean-only: `MutBorrowComponents` at a mutable-borrow core, read through a reserved-borrow core
    `resBorrow(a, c, b, f)` as the mutable borrow `&b mut (f | c)`. Proof-only. -/
def MutBorrowCoreComponents (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (m : BC.ExtSubtypeMode) (α₀ : Lifetime) (promise₀ : BC.Value) (child : Value)
    (K : BC.Value) : Prop :=
  (∃ (b : Option Lifetime) (p c : BC.Value), K = .mutBorrow b p c ∧
      MutBorrowComponents D Δ Γ m α₀ promise₀ child b p c) ∨
    ∃ (a b : Option Lifetime) (c f : BC.Value), K = .resBorrow a c b f ∧
      MutBorrowComponents D Δ Γ m α₀ promise₀ child b f c

section Steps

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {α₀ : Lifetime}
  {promise₀ : BC.Value} {child : Value}

/-- The hypotheses under which the child view is carried along the chain. -/
structure MutBorrowChainHyps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (m : BC.ExtSubtypeMode) (α₀ : Lifetime) (promise₀ : BC.Value) (child : Value) : Prop where
  hD : D.WellFormed
  hm : m.IsShared
  hwp : promise₀.WellFormed D Δ.toBC
  hwc : ∃ (Γwf : LftCtx) (Αwf : BC.LftSet) (allow : Bool), child.WellFormed D Δ Γwf Αwf allow
  hsat : ∀ γ, LftLe Γ γ (some α₀) →
    Value.SatBelowMode Γ ∅ (BC.ExtSubtypeMode.cross Γ m γ) child

private theorem promise_wf (H : MutBorrowChainHyps D Δ Γ m α₀ promise₀ child) {p : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict p promise₀ ∨
      ((∃ ρ, m = .sharedExists ρ) ∧ BC.Compat D promise₀ p)) :
    BC.Compat D p promise₀ := by
  rcases h with h | ⟨-, h⟩
  · exact h.toCompatRec_target H.hD H.hwp.toL (H.hwp.toLayout.closed _)
  · exact .symm h

/-- A content step in `shared-strict` (contravariant promise step `p' ≤ p`, covariant content
    step `c ≤ c'`) keeps the components, at a lifetime `b'^? ≤ b^?`. -/
private theorem comp_strict (H : MutBorrowChainHyps D Δ Γ m α₀ promise₀ child)
    {b b' : Option Lifetime} {p p' c c' : BC.Value}
    (hC : MutBorrowComponents D Δ Γ m α₀ promise₀ child b p c) (hbb : LftGe Γ b b')
    (hp : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict p' p)
    (hc : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict c c') :
    MutBorrowComponents D Δ Γ m α₀ promise₀ child b' p' c' := by
  obtain ⟨hge, hpr, M, hM, hv⟩ := hC
  refine ⟨LftLe.trans hbb hge, ?_, ?_⟩
  · rcases hpr with hpr | ⟨hex, hpr⟩
    · exact .inl (BC.ExtSubtype.trans_ext hp hpr)
    · have hpw : p.WellFormed D Δ.toBC :=
        ((hpr.wfLayout_fwd H.hD H.hwp.toLayout)).toWF
      exact .inr ⟨hex, .trans hpr (.symm (hp.toCompatRec_target H.hD hpw.toL
        (hpw.toLayout.closed _)))⟩
  · rcases hM with rfl | ⟨ρ, x, hmρ, rfl, hxα, hx⟩
    · refine ⟨_, .inl rfl, ?_⟩
      rw [H.hm.strict_eq] at hv ⊢
      obtain ⟨Γwf, Αwf, allow, hwc⟩ := H.hwc
      exact SharedSubtypeVT.trans BC.ExtSubtypeMode.isShared_sharedStrict H.hD hwc
        Value.SatBelowMode.sharedStrict hv hc
    · refine ⟨_, .inr ⟨ρ, x, hmρ, rfl, hxα, ?_⟩, ?_⟩
      · rcases hx with hx | hx
        · exact .inl hx
        · exact .inr (LftLe.trans hbb hx)
      · exact .existsSubsume rfl hv
          (BC.ExtSubtype.strict_to_shared (BC.ExtSubtypeMode.isShared_sharedExists x) hc)

/-- A content step in `cross(Γ, shared-exists(ρ^?), b'^?)` (ExtSubtype-MutableBorrow-Exists,
    compatible promises) keeps the components, at a lifetime `b'^? ≤ b^?`. -/
private theorem comp_exists (H : MutBorrowChainHyps D Δ Γ m α₀ promise₀ child)
    {ρ b b' : Option Lifetime} {p p' c c' : BC.Value} (hmρ : m = .sharedExists ρ)
    (hC : MutBorrowComponents D Δ Γ m α₀ promise₀ child b p c) (hbb : LftGe Γ b b')
    (hp : BC.Compat D p p')
    (hc : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (BC.ExtSubtypeMode.cross Γ m b') c c') :
    MutBorrowComponents D Δ Γ m α₀ promise₀ child b' p' c' := by
  have hpc := promise_wf H hC.2.1
  obtain ⟨hge, -, M, hM, hv⟩ := hC
  have hge' : LftLe Γ b' (some α₀) := LftLe.trans hbb hge
  refine ⟨hge', .inr ⟨⟨ρ, hmρ⟩, .trans (.symm hpc) hp⟩, ?_⟩
  have hsat := H.hsat b' hge'
  subst hmρ
  -- the view, brought to a shared mode `shared-exists(y^?)` with `y` below the current one
  have lift : ∀ {y : Option Lifetime},
      BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b' = .sharedExists y →
      (∀ x, M = .sharedExists x → LftLe Γ ρ x ∨ LftLe Γ b x → LftLe Γ y x) →
      SharedSubtypeVT D Δ Γ (.sharedExists y) child c := by
    intro y hy hlow
    rcases hM with rfl | ⟨ρ', x, hmρ', rfl, -, hx⟩
    · rw [hy] at hsat
      exact SharedSubtypeVT.liftStrict Γ (BC.ExtSubtypeMode.isShared_sharedExists y)
        hsat.shc hv
    · cases hmρ'
      exact .lower rfl (hlow x rfl hx) hv
  by_cases h₁ : LftLe Γ ρ b'
  · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b' = .sharedExists ρ := by
      simp [BC.ExtSubtypeMode.cross, h₁]
    rw [hx] at hc
    have hv' := lift hx fun x _ hx => by
      rcases hx with hx | hx
      · exact hx
      · exact LftLe.trans h₁ (LftLe.trans hbb hx)
    exact ⟨_, .inr ⟨ρ, ρ, rfl, rfl, LftLe.trans h₁ hge', .inl (.refl rfl)⟩,
      .existsSubsume rfl hv' hc⟩
  · by_cases h₂ : LftLe Γ b' ρ
    · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b' = .sharedExists b' := by
        simp [BC.ExtSubtypeMode.cross, h₁, h₂]
      rw [hx] at hc
      have hv' := lift hx fun x _ hx => by
        rcases hx with hx | hx
        · exact LftLe.trans h₂ hx
        · exact LftLe.trans hbb hx
      exact ⟨_, .inr ⟨ρ, b', rfl, rfl, hge', .inr (.refl rfl)⟩, .existsSubsume rfl hv' hc⟩
    · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b' = .sharedStrict := by
        simp [BC.ExtSubtypeMode.cross, h₁, h₂]
      rw [hx] at hc
      have hC' : MutBorrowComponents D Δ Γ (.sharedExists ρ) α₀ promise₀ child b p c :=
        ⟨hge, .inr ⟨⟨ρ, rfl⟩, .symm hpc⟩, M, hM, hv⟩
      exact (comp_strict H hC' hbb (BC.ExtSubtype.refl_ext _) hc).2.2

/-- One core step keeps the components. -/
private theorem comp_step (H : MutBorrowChainHyps D Δ Γ m α₀ promise₀ child) {a b : BC.Value}
    (hs : BC.MutBorrowCoreStep D Δ.toBC Γ m a b)
    (ha : MutBorrowCoreComponents D Δ Γ m α₀ promise₀ child a) :
    MutBorrowCoreComponents D Δ Γ m α₀ promise₀ child b := by
  cases hs with
  | mutBorrow ha' hb' hge hp hc =>
      subst ha' hb'
      rcases ha with ⟨b₁, p₁, c₁, he, hC⟩ | ⟨_, _, _, _, he, _⟩
      · injection he with h₁ h₂ h₃
        rw [BC.LftVar.monadLift_inj] at h₁
        subst h₁ h₂ h₃
        exact .inl ⟨_, _, _, rfl, comp_strict H hC hge hp hc⟩
      · cases he
  | mutBorrowExists ha' hb' hmρ hge hp hc =>
      subst ha' hb'
      rcases ha with ⟨b₁, p₁, c₁, he, hC⟩ | ⟨_, _, _, _, he, _⟩
      · injection he with h₁ h₂ h₃
        rw [BC.LftVar.monadLift_inj] at h₁
        subst h₁ h₂ h₃
        exact .inl ⟨_, _, _, rfl, comp_exists H hmρ hC hge hp hc⟩
      · cases he
  | resBorrow ha' hb' _ hge hp hf =>
      subst ha' hb'
      rcases ha with ⟨_, _, _, he, _⟩ | ⟨a₁, b₁, c₁, f₁, he, hC⟩
      · cases he
      · injection he with h₁ h₂ h₃ h₄
        rw [BC.LftVar.monadLift_inj] at h₃
        subst h₂ h₃ h₄
        exact .inr ⟨_, _, _, _, rfl, comp_strict H hC hge hf hp⟩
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

/-- A chain of core steps keeps the components. -/
theorem MutBorrowCoreComponents.chain (H : MutBorrowChainHyps D Δ Γ m α₀ promise₀ child)
    {a b : BC.Value}
    (hs : BC.MutBorrowCoreChain D Δ.toBC Γ m a b)
    (ha : MutBorrowCoreComponents D Δ Γ m α₀ promise₀ child a) :
    MutBorrowCoreComponents D Δ Γ m α₀ promise₀ child b := by
  induction hs with
  | refl => exact ha
  | tail _ hs ih => exact comp_step H hs ih

/-- Components obtained in `shared-strict` hold in any shared mode. -/
theorem MutBorrowCoreComponents.ofStrict (hm : m.IsShared) {K : BC.Value}
    (h : MutBorrowCoreComponents D Δ Γ .sharedStrict α₀ promise₀ child K) :
    MutBorrowCoreComponents D Δ Γ m α₀ promise₀ child K := by
  have conv : ∀ {b : Option Lifetime} {p c : BC.Value},
      MutBorrowComponents D Δ Γ .sharedStrict α₀ promise₀ child b p c →
      MutBorrowComponents D Δ Γ m α₀ promise₀ child b p c := by
    intro b p c hC
    obtain ⟨hge, hpr, M, hM, hv⟩ := hC
    refine ⟨hge, ?_, M, ?_, hv⟩
    · rcases hpr with hpr | ⟨⟨_, h⟩, _⟩
      · exact .inl hpr
      · cases h
    · rcases hM with rfl | ⟨_, _, h, _⟩
      · exact .inl (by rw [hm.strict_eq]; rfl)
      · cases h
  rcases h with ⟨b, p, c, rfl, hC⟩ | ⟨a, b, c, f, rfl, hC⟩
  · exact .inl ⟨b, p, c, rfl, conv hC⟩
  · exact .inr ⟨a, b, c, f, rfl, conv hC⟩

end Steps

/-- The content mode `cross(Γ, shared-exists(ρ^?), γ^?)` of SharedSubtype-MutableBorrow-Exists is a
    child mode at `γ^? ≤ α₀`. -/
theorem MutBorrowChildMode.cross {Γ : BC.LftCtx} {m : BC.ExtSubtypeMode} {ρ γ : Option Lifetime}
    {α₀ : Lifetime} (hmρ : m = .sharedExists ρ) (hγ : LftLe Γ γ (some α₀)) :
    MutBorrowChildMode Γ m α₀ γ (BC.ExtSubtypeMode.cross Γ m γ) := by
  subst hmρ
  by_cases h₁ : LftLe Γ ρ γ
  · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ = .sharedExists ρ := by
      simp [BC.ExtSubtypeMode.cross, h₁]
    rw [hx]
    exact .inr ⟨ρ, ρ, rfl, rfl, LftLe.trans h₁ hγ, .inl (.refl rfl)⟩
  · by_cases h₂ : LftLe Γ γ ρ
    · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ = .sharedExists γ := by
        simp [BC.ExtSubtypeMode.cross, h₁, h₂]
      rw [hx]
      exact .inr ⟨ρ, γ, rfl, rfl, hγ, .inr (.refl rfl)⟩
    · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ = .sharedStrict := by
        simp [BC.ExtSubtypeMode.cross, h₁, h₂]
      rw [hx]
      exact .inl rfl

/-- The child modes of the view of a mutable borrow below its mutable-borrow content: the hidden
    constraints of the child in `cross(Γ, m, γ^?)` hold for every `γ^? ≤ α₀`. -/
theorem Value.SatBelowMode.mutBorrow_cross {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (hm : m.IsShared) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {promise₀ promise : BC.Value} {child : Value}
    (h : Value.SatBelowMode Γ ∅ m (.mutBorrow ℓ α₀ α promise₀ promise child)) :
    ∀ γ, LftLe Γ γ (some α₀) → Value.SatBelowMode Γ ∅ (BC.ExtSubtypeMode.cross Γ m γ) child := by
  intro γ hγ
  rcases hm with rfl | ⟨ρ, rfl⟩
  · exact Value.SatBelowMode.sharedStrict
  · exact Value.SatBelowMode.crossMutBorrow rfl hγ h

/-- **Components of a shared view of a mutable borrow at a mutable-borrow spine** (Lean-only
    restatement of `SharedSubtypeVT.mutBorrow_components`, generalised to spine targets): in a
    shared mode whose `shared-exists` lifetime is live, the view of
    `MB(ℓ, α₀, α^?, τ_(p,0), τ_p, v_c)` at a mutable-borrow spine has the components
    `MutBorrowCoreComponents` at the core of the spine. -/
theorem SharedSubtypeVT.mutBorrow_spine_components {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) :
    ∀ {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value},
      SharedSubtypeVT D Δ Γ m v τ →
      ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {promise₀ promise : BC.Value}
        {child : Value},
        v = .mutBorrow ℓ α₀ α promise₀ promise child →
        promise₀.WellFormed D Δ.toBC →
        (∃ (Γwf : LftCtx) (Αwf : BC.LftSet) (allow : Bool), child.WellFormed D Δ Γwf Αwf allow) →
        m.IsShared → (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ ρ) →
        Value.SatBelowMode Γ ∅ m v → τ.MutBorrowSpine Γ →
        MutBorrowCoreComponents D Δ Γ m α₀ promise₀ child τ.shrCore := by
  intro Γ m v τ h
  induction h with
  | mutBorrow hv ht hge hp hc =>
      intro ℓ α₀ α promise₀ promise child hv₀ _ _ hm _ _ _
      subst hv₀ ht
      cases hv
      rw [hm.strict_eq] at hp hc
      exact .inl ⟨_, _, _, rfl, hge, .inl hp, _, .inl (by rw [hm.strict_eq]), hc⟩
  | mutBorrowExists hv ht hmρ hgeγ hge hc hs hb _ =>
      intro ℓ α₀ α promise₀ promise child hv₀ hwp hwc hm hρ hsat _
      subst hv₀ ht
      cases hv
      have H : MutBorrowChainHyps D Δ _ _ _ _ _ :=
        ⟨hD, hm, hwp, hwc, hsat.mutBorrow_cross hm⟩
      have hch := (BC.ExtSubtype.mutBorrow_target_chain hb hm hρ).2
      exact MutBorrowCoreComponents.chain H hch
        (.inl ⟨_, _, _, rfl, hgeγ, .inr ⟨⟨_, hmρ⟩, hc⟩, _, MutBorrowChildMode.cross hmρ hgeγ, hs⟩)
  | existsSubsume _ _ hs ih =>
      intro ℓ α₀ α promise₀ promise child hv₀ hwp hwc hm hρ hsat hsp
      subst hv₀
      obtain ⟨hsp₁, hch⟩ := hs.mutBorrowCore_chain ⟨rfl, rfl⟩ hρ hm hsp
      exact MutBorrowCoreComponents.chain ⟨hD, hm, hwp, hwc, hsat.mutBorrow_cross hm⟩ hch
        (ih rfl hwp hwc hm hρ hsat hsp₁)
  | lower hm' hle _ ih =>
      intro ℓ α₀ α promise₀ promise child hv₀ hwp hwc hm hρ hsat hsp
      -- TODO(exadt-w4): SharedSubtype-Lower: the inner view is in `shared-exists(ρ^?)` with
      -- `Γ ⊢ ρ'^? ≤ ρ^?` (`m = shared-exists(ρ'^?)`); carrying the child along the inner chain
      -- lifts `shared-strict` child views to `cross(Γ, shared-exists(ρ^?), b^?)`, which needs the
      -- hidden constraints of the child in modes up to `shared-exists(ρ^?)`
      -- (`Value.SatBelowMode Γ ∅ (shared-exists(ρ^?)) v`), while only those below `ρ'^?` are
      -- given (`ShcProv` at `m`).
      sorry
  | mutLoanRight hτ _ ih =>
      intro ℓ α₀ α promise₀ promise child hv₀ hwp hwc hm _ _ hsp
      subst hτ
      simp only [BC.Value.MutBorrowSpine, BC.LftVar.toFree?_monadLift] at hsp
      rw [LftCtx.kill_eq_of_dead hsp.1] at ih
      exact (ih hv₀ hwp hwc BC.ExtSubtypeMode.isShared_sharedStrict (fun _ h => by cases h)
        Value.SatBelowMode.sharedStrict hsp.2).ofStrict hm
  | shrLoanRight hτ _ ih =>
      intro ℓ α₀ α promise₀ promise child hv₀ hwp hwc hm hρ hsat hsp
      subst hτ
      exact ih hv₀ hwp hwc hm hρ hsat hsp
  | resLoanDeadRight hτ _ _ _ _ ih =>
      intro ℓ α₀ α promise₀ promise child hv₀ hwp hwc hm hρ hsat hsp
      subst hτ
      exact ih hv₀ hwp hwc hm hρ hsat hsp
  | resBorrowRight hτ _ ih =>
      intro ℓ α₀ α promise₀ promise child hv₀ hwp hwc hm hρ hsat _
      subst hτ
      rcases ih hv₀ hwp hwc hm hρ hsat trivial with ⟨b, p, c, he, hC⟩ | ⟨_, _, _, _, he, _⟩
      · injection he with h₁ h₂ h₃
        rw [BC.LftVar.monadLift_inj] at h₁
        subst h₁ h₂ h₃
        exact .inr ⟨_, _, _, _, rfl, hC⟩
      · cases he
  | bot hτ _ =>
      intro ℓ α₀ α promise₀ promise child _ _ _ _ _ _ hsp
      subst hτ
      exact hsp.elim
  | lit hv | var hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv
  | mutLoan hv | mutLoanExists hv | virtualMutLoan hv | virtualMutLoanExists hv
  | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv | virtualMutLoanSkip hv
  | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv | resBorrowExists hv | cyclicResBorrow hv
  | cyclicResBorrowExists hv | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv
  | resLoanExists hv | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv
  | activatedResLoanSkip hv | box hv | tuple hv | botBot hv | botEnter hv | shrLoanLeft hv
  | adt hv | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | fnPtr hv | ghost hv =>
      intro ℓ α₀ α promise₀ promise child hv₀
      subst hv₀
      cases hv

/-- **Components of a shared view of a mutable borrow at a mutable-borrow type** (Lean-only
    restatement of `SharedSubtypeVT.mutBorrow_components`, whose `shared-strict` conclusions are
    false for SharedSubtype-MutableBorrow-Exists): `α₀ ≥ β`, the promise `p` below the stored
    promise in `shared-strict` or (in `shared-exists`) compatible with it, and the child below `τ`
    in a mode of `MutBorrowChildMode`. -/
theorem SharedSubtypeVT.mutBorrow_components_range {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
    {α : Option Lifetime} {promise₀ promise p τ : BC.Value} {child : Value}
    (hD : D.WellFormed) (hwp : promise₀.WellFormed D Δ.toBC)
    (hwc : ∃ (Γwf : LftCtx) (Αwf : BC.LftSet) (allow : Bool), child.WellFormed D Δ Γwf Αwf allow)
    (hm : m.IsShared) (hρ : ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ ρ)
    (hsat : Value.SatBelowMode Γ ∅ m (.mutBorrow ℓ α₀ α promise₀ promise child))
    (h : SharedSubtypeVT D Δ Γ m (.mutBorrow ℓ α₀ α promise₀ promise child)
      (.mutBorrow β p τ)) :
    MutBorrowComponents D Δ Γ m α₀ promise₀ child β p τ := by
  rcases h.mutBorrow_spine_components hD rfl hwp hwc hm hρ hsat trivial with
    ⟨b, p', c, he, hC⟩ | ⟨_, _, _, _, he, _⟩
  · simp only [BC.Value.shrCore] at he
    injection he with h₁ h₂ h₃
    rw [BC.LftVar.monadLift_inj] at h₁
    subst h₁ h₂ h₃
    exact hC
  · simp only [BC.Value.shrCore] at he
    cases he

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

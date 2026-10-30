/-
  BorrowCheck.LLBCA.Proofs.Typing.MutBorrowContentB — the content of a bounded shared view of a
  mutable borrow by SharedSubtype-MutableBorrow-Exists, carried to the target content.

  SharedSubtype-MutableBorrow-Exists (bounded copy) sees the content `v_c` at an intermediate
  `τ''_c` in `cross(Γ, shared-exists(ρ^?), γ^?)` (bounds `α₀ :: U`), and relates the borrow types
  `&γ^? mut (τ''_p | τ''_c) ≤ &β^? mut (τ'_p | τ'_c)` by extended subtyping in `shared-exists(ρ^?)`.
  The BC premise is a chain of mutable/reserved-borrow core steps
  (`BC.ExtSubtype.mutBorrow_target_chain`); the content view is carried along it, lowered
  (SharedSubtype-Lower, bounded: the modes stay below `α₀` and the bounds `U` of the borrow's
  view) to each content mode `cross(Γ, shared-exists(ρ^?), b^?)` and composed with each content
  step
  (SharedSubtype-Exists-Subsume; `SharedSubtypeVTB.trans` in `shared-strict`;
  `SharedSubtypeVTB.liftStrict` when a strict view meets a `shared-exists` step). The views at
  mutable-borrow spines (SharedSubtype-Exists-Subsume, -Lower and the loan rules on the right)
  are handled by `SharedSubtypeVTB.mutBorrow_spine_content`. The bounded
  counterpart of `SharedSubtypeVT.mutBorrow_spine_components` (`MutBorrowComponents.lean`), whose
  SharedSubtype-Lower case lacks this saturation.

  Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTransB
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSpineInversion

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

/-- Lean-only: the modes of the content view carried along a chain in mode `m`, at a core of
    lifetime `b^?`: `shared-strict`, or (when `m = shared-exists(ρ^?)`) `shared-exists(x^?)` with
    `Γ ⊢ x^? ≤ α₀`, `x^?` below every bound of `U`, and `Γ ⊢ ρ^? ≤ x^?` or `Γ ⊢ b^? ≤ x^?`.
    Proof-only. -/
def MutBorrowContentModeB (Γ : BC.LftCtx) (m : BC.ExtSubtypeMode) (α₀ : Lifetime)
    (U : List (Option Lifetime)) (b : Option Lifetime) (M : BC.ExtSubtypeMode) : Prop :=
  M = .sharedStrict ∨ ∃ ρ x, m = .sharedExists ρ ∧ M = .sharedExists x ∧
    LftLe Γ x (some α₀) ∧ (∀ u ∈ U, LftLe Γ x u) ∧ (LftLe Γ ρ x ∨ LftLe Γ b x)

/-- Lean-only: the content of a mutable-borrow core `&b^? mut (p | c)` (or of a reserved-borrow
    core `resBorrow(a, c, b, f)`) reached by the content view of a mutable borrow of initial
    lifetime `α₀` seen in `m` with bounds `U`: `Γ ⊢ b^? ≤ α₀` and `v_c ⊑ c` in a mode of
    `MutBorrowContentModeB`, bounded by `α₀ :: U`. Proof-only. -/
def MutBorrowContentB (D : BC.DeclCtx) (Δ : TyVarCtx) (U : List (Option Lifetime)) (Γ : LftCtx)
    (m : BC.ExtSubtypeMode) (α₀ : Lifetime) (child : Value) (K : BC.Value) : Prop :=
  (∃ (b : Option Lifetime) (p c : BC.Value), K = .mutBorrow b p c ∧ LftLe Γ b (some α₀) ∧
      ∃ M, MutBorrowContentModeB Γ m α₀ U b M ∧ SharedSubtypeVTB D Δ (some α₀ :: U) Γ M child c) ∨
    ∃ (a b : Option Lifetime) (c f : BC.Value), K = .resBorrow a c b f ∧ LftLe Γ b (some α₀) ∧
      ∃ M, MutBorrowContentModeB Γ m α₀ U b M ∧ SharedSubtypeVTB D Δ (some α₀ :: U) Γ M child c

/-- Lean-only: the hypotheses under which the content view is carried along a chain.
    Proof-only. -/
structure MutBorrowContentHypsB (D : BC.DeclCtx) (Δ : TyVarCtx) (U : List (Option Lifetime))
    (Γ : LftCtx) (α₀ : Lifetime) (child : Value) : Prop where
  hD : D.WellFormed
  hwc : ∃ (Γwf : LftCtx) (Αwf : BC.LftSet) (allow : Bool), child.WellFormed D Δ Γwf Αwf allow
  hsatU : Value.SatBelowModes Γ ∅ (some α₀ :: U) child

section

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx}
  {m : BC.ExtSubtypeMode} {α₀ : Lifetime} {child : Value}

private theorem below_cons {x : Option Lifetime} (hxα : LftLe Γ x (some α₀))
    (hxU : ∀ u ∈ U, LftLe Γ x u) : ∀ u ∈ some α₀ :: U, LftLe Γ x u := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hxα
  · exact hxU u hu

/-- A content step in `shared-strict` at a lifetime `b'^? ≤ b^?`. -/
private theorem content_strict (H : MutBorrowContentHypsB D Δ U Γ α₀ child)
    {b b' : Option Lifetime} {c c' : BC.Value} {M : BC.ExtSubtypeMode}
    (hM : MutBorrowContentModeB Γ m α₀ U b M)
    (hv : SharedSubtypeVTB D Δ (some α₀ :: U) Γ M child c) (hbb : LftLe Γ b' b)
    (hc : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict c c') :
    ∃ M', MutBorrowContentModeB Γ m α₀ U b' M' ∧
      SharedSubtypeVTB D Δ (some α₀ :: U) Γ M' child c' := by
  rcases hM with rfl | ⟨ρ, x, hmρ, rfl, hxα, hxU, hx⟩
  · obtain ⟨Γwf, Αwf, allow, hwc⟩ := H.hwc
    exact ⟨_, .inl rfl, SharedSubtypeVTB.trans BC.ExtSubtypeMode.isShared_sharedStrict H.hD hwc
      Value.SatBelowMode.sharedStrict H.hsatU (fun _ h => by cases h) hv hc⟩
  · refine ⟨_, .inr ⟨ρ, x, hmρ, rfl, hxα, hxU, ?_⟩, .existsSubsume rfl hv
      (BC.ExtSubtype.strict_to_shared (BC.ExtSubtypeMode.isShared_sharedExists x) hc)⟩
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (LftLe.trans hbb hx)

/-- A content step in `cross(Γ, shared-exists(ρ^?), b'^?)` at a lifetime `b'^? ≤ b^?`, the mode
    lifetime `ρ^?` below the bounds. -/
private theorem content_exists (H : MutBorrowContentHypsB D Δ U Γ α₀ child)
    {ρ b b' : Option Lifetime} (hmρ : m = .sharedExists ρ) (hρU : ∀ u ∈ U, LftLe Γ ρ u)
    {c c' : BC.Value} {M : BC.ExtSubtypeMode}
    (hM : MutBorrowContentModeB Γ m α₀ U b M)
    (hv : SharedSubtypeVTB D Δ (some α₀ :: U) Γ M child c)
    (hbb : LftLe Γ b' b) (hbα : LftLe Γ b (some α₀))
    (hc : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b')
      c c') :
    ∃ M', MutBorrowContentModeB Γ m α₀ U b' M' ∧
      SharedSubtypeVTB D Δ (some α₀ :: U) Γ M' child c' := by
  subst hmρ
  -- the view brought to `shared-exists(y^?)`, `y` below the current mode and the bounds
  have lift : ∀ {y : Option Lifetime}, LftLe Γ y (some α₀) → (∀ u ∈ U, LftLe Γ y u) →
      (∀ x, LftLe Γ ρ x ∨ LftLe Γ b x → LftLe Γ y x) →
      SharedSubtypeVTB D Δ (some α₀ :: U) Γ (.sharedExists y) child c := by
    intro y hyα hyU hlow
    rcases hM with rfl | ⟨ρ', x, hmρ', rfl, hxα, hxU, hx⟩
    · refine SharedSubtypeVTB.liftStrict Γ (BC.ExtSubtypeMode.isShared_sharedExists y) ?_ hv
      cases y with
      | none =>
          intro c hc
          simp [Value.sharedHiddenConstraints_none] at hc
      | some r => exact (H.hsatU (some r) (below_cons hyα hyU) (fun _ _ => by simp)).shc
    · cases hmρ'
      exact .lower rfl (hlow x hx) (below_cons hxα hxU) hv
  have hb'α := LftLe.trans hbb hbα
  by_cases h₁ : LftLe Γ ρ b'
  · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b' = .sharedExists ρ := by
      simp [BC.ExtSubtypeMode.cross, h₁]
    rw [hx] at hc
    have hv' := lift (LftLe.trans h₁ hb'α) hρU fun x hx => by
      rcases hx with hx | hx
      · exact hx
      · exact LftLe.trans h₁ (LftLe.trans hbb hx)
    exact ⟨_, .inr ⟨ρ, ρ, rfl, rfl, LftLe.trans h₁ hb'α, hρU, .inl (.refl rfl)⟩,
      .existsSubsume rfl hv' hc⟩
  · by_cases h₂ : LftLe Γ b' ρ
    · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b' = .sharedExists b' := by
        simp [BC.ExtSubtypeMode.cross, h₁, h₂]
      rw [hx] at hc
      have hb'U : ∀ u ∈ U, LftLe Γ b' u := fun u hu => LftLe.trans h₂ (hρU u hu)
      have hv' := lift hb'α hb'U fun x hx => by
        rcases hx with hx | hx
        · exact LftLe.trans h₂ hx
        · exact LftLe.trans hbb hx
      exact ⟨_, .inr ⟨ρ, b', rfl, rfl, hb'α, hb'U, .inr (.refl rfl)⟩,
        .existsSubsume rfl hv' hc⟩
    · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b' = .sharedStrict := by
        simp [BC.ExtSubtypeMode.cross, h₁, h₂]
      rw [hx] at hc
      exact content_strict H hM hv hbb hc

private theorem content_step (H : MutBorrowContentHypsB D Δ U Γ α₀ child)
    (hρU : ∀ ρ, m = .sharedExists ρ → ∀ u ∈ U, LftLe Γ ρ u) {a b : BC.Value}
    (hs : BC.MutBorrowCoreStep D Δ.toBC Γ m a b)
    (ha : MutBorrowContentB D Δ U Γ m α₀ child a) : MutBorrowContentB D Δ U Γ m α₀ child b := by
  cases hs with
  | mutBorrow ha' hb' hge _ hc =>
      subst ha' hb'
      rcases ha with ⟨b₁, p₁, c₁, he, hbα, M, hM, hv⟩ | ⟨_, _, _, _, he, _⟩
      · injection he with h₁ h₂ h₃
        rw [BC.LftVar.monadLift_inj] at h₁
        subst h₁ h₂ h₃
        obtain ⟨M', hM', hv'⟩ := content_strict H hM hv hge hc
        exact .inl ⟨_, _, _, rfl, LftLe.trans hge hbα, M', hM', hv'⟩
      · cases he
  | mutBorrowExists ha' hb' hmρ hge _ hc =>
      subst ha' hb'
      rcases ha with ⟨b₁, p₁, c₁, he, hbα, M, hM, hv⟩ | ⟨_, _, _, _, he, _⟩
      · injection he with h₁ h₂ h₃
        rw [BC.LftVar.monadLift_inj] at h₁
        subst h₁ h₂ h₃
        rw [hmρ] at hc
        obtain ⟨M', hM', hv'⟩ := content_exists H hmρ (hρU _ hmρ) hM hv hge hbα hc
        exact .inl ⟨_, _, _, rfl, LftLe.trans hge hbα, M', hM', hv'⟩
      · cases he
  | resBorrow ha' hb' _ hge hp _ =>
      subst ha' hb'
      rcases ha with ⟨_, _, _, he, _⟩ | ⟨a₁, b₁, c₁, f₁, he, hbα, M, hM, hv⟩
      · cases he
      · injection he with h₁ h₂ h₃ h₄
        rw [BC.LftVar.monadLift_inj] at h₃
        subst h₂ h₃ h₄
        obtain ⟨M', hM', hv'⟩ := content_strict H hM hv hge hp
        exact .inr ⟨_, _, _, _, rfl, LftLe.trans hge hbα, M', hM', hv'⟩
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

theorem MutBorrowContentB.chain (H : MutBorrowContentHypsB D Δ U Γ α₀ child)
    (hρU : ∀ ρ, m = .sharedExists ρ → ∀ u ∈ U, LftLe Γ ρ u)
    {a b : BC.Value} (hs : BC.MutBorrowCoreChain D Δ.toBC Γ m a b)
    (ha : MutBorrowContentB D Δ U Γ m α₀ child a) : MutBorrowContentB D Δ U Γ m α₀ child b := by
  induction hs with
  | refl => exact ha
  | tail _ hs ih => exact content_step H hρU hs ih

/-- The content in a mode is the content in a mode whose `shared-exists` lifetime is shorter. -/
theorem MutBorrowContentB.mono_mode {m' : BC.ExtSubtypeMode}
    (hmm : ∀ ρ, m = .sharedExists ρ → ∃ ρ', m' = .sharedExists ρ' ∧ LftLe Γ ρ' ρ)
    {K : BC.Value} (h : MutBorrowContentB D Δ U Γ m α₀ child K) :
    MutBorrowContentB D Δ U Γ m' α₀ child K := by
  have conv : ∀ {b : Option Lifetime} {M : BC.ExtSubtypeMode},
      MutBorrowContentModeB Γ m α₀ U b M → MutBorrowContentModeB Γ m' α₀ U b M := by
    intro b M hM
    rcases hM with rfl | ⟨ρ, x, hmρ, rfl, hxα, hxU, hx⟩
    · exact .inl rfl
    · obtain ⟨ρ', hm', hle⟩ := hmm ρ hmρ
      refine .inr ⟨ρ', x, hm', rfl, hxα, hxU, ?_⟩
      rcases hx with hx | hx
      · exact .inl (LftLe.trans hle hx)
      · exact .inr hx
  rcases h with ⟨b, p, c, rfl, hbα, M, hM, hv⟩ | ⟨a, b, c, f, rfl, hbα, M, hM, hv⟩
  · exact .inl ⟨b, p, c, rfl, hbα, M, conv hM, hv⟩
  · exact .inr ⟨a, b, c, f, rfl, hbα, M, conv hM, hv⟩

end

/-- **The content of a bounded shared view of a mutable borrow at a mutable-borrow spine**
    (Lean-only): in a shared mode whose `shared-exists` lifetime is live and below the bounds `U`,
    the view of `MB(ℓ, α₀, α^?, τ_(p,0), τ_p, v_c)` at a mutable-borrow spine sees `v_c` at the
    content of the spine's core (`MutBorrowContentB`). -/
theorem SharedSubtypeVTB.mutBorrow_spine_content {D : BC.DeclCtx} {Δ : TyVarCtx} :
    ∀ {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
      {τ : BC.Value}, SharedSubtypeVTB D Δ U Γ m v τ →
      ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {promise₀ promise : BC.Value}
        {child : Value},
        v = .mutBorrow ℓ α₀ α promise₀ promise child →
        MutBorrowContentHypsB D Δ U Γ α₀ child →
        m.IsShared → (∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ ρ) →
        (∀ ρ, m = .sharedExists ρ → ∀ u ∈ U, LftLe Γ ρ u) → τ.MutBorrowSpine Γ →
        MutBorrowContentB D Δ U Γ m α₀ child τ.shrCore := by
  intro U Γ m v τ h
  induction h with
  | mutBorrow hv ht hge _ hc =>
      intro ℓ α₀ α promise₀ promise child hv₀ _ hm _ _ _
      subst hv₀ ht
      cases hv
      rw [hm.strict_eq] at hc
      exact .inl ⟨_, _, _, rfl, hge, _, .inl rfl,
        SharedSubtypeVTB.liftStrict Γ BC.ExtSubtypeMode.isShared_sharedStrict
          (fun _ h => by simp [Value.sharedHiddenConstraints] at h) hc⟩
  | @mutBorrowExists U₁ Γ₁ m₁ _ _ ρ _ α₀₁ _ γ _ _ _ _ _ _ _ _ hv ht hmρ hgeγ _ _ hcur hb _ =>
      intro ℓ α₀ α promise₀ promise child hv₀ H hm hρ hρU _
      have hM₀ : MutBorrowContentModeB Γ₁ m₁ α₀₁ U₁ γ (BC.ExtSubtypeMode.cross Γ₁ m₁ γ) := by
        subst hmρ
        by_cases h₁ : LftLe Γ₁ ρ γ
        · have hx : BC.ExtSubtypeMode.cross Γ₁ (.sharedExists ρ) γ = .sharedExists ρ := by
            simp [BC.ExtSubtypeMode.cross, h₁]
          rw [hx]
          exact .inr ⟨ρ, ρ, rfl, rfl, LftLe.trans h₁ hgeγ, hρU _ rfl, .inl (.refl rfl)⟩
        · by_cases h₂ : LftLe Γ₁ γ ρ
          · have hx : BC.ExtSubtypeMode.cross Γ₁ (.sharedExists ρ) γ = .sharedExists γ := by
              simp [BC.ExtSubtypeMode.cross, h₁, h₂]
            rw [hx]
            exact .inr ⟨ρ, γ, rfl, rfl, hgeγ, fun u hu => LftLe.trans h₂ (hρU _ rfl u hu),
              .inr (.refl rfl)⟩
          · have hx : BC.ExtSubtypeMode.cross Γ₁ (.sharedExists ρ) γ = .sharedStrict := by
              simp [BC.ExtSubtypeMode.cross, h₁, h₂]
            rw [hx]
            exact .inl rfl
      have hch := (BC.ExtSubtype.mutBorrow_target_chain hb hm hρ).2
      subst hv₀ ht
      cases hv
      exact MutBorrowContentB.chain H hρU hch (.inl ⟨_, _, _, rfl, hgeγ, _, hM₀, hcur⟩)
  | existsSubsume _ _ hs ih =>
      intro ℓ α₀ α promise₀ promise child hv₀ H hm hρ hρU hsp
      subst hv₀
      obtain ⟨hsp₁, hch⟩ := hs.mutBorrowCore_chain ⟨rfl, rfl⟩ hρ hm hsp
      exact MutBorrowContentB.chain H hρU hch (ih rfl H hm hρ hρU hsp₁)
  | lower hm' hle hU _ ih =>
      intro ℓ α₀ α promise₀ promise child hv₀ H _ hρ _ hsp
      exact (ih hv₀ H (BC.ExtSubtypeMode.isShared_sharedExists _)
        (fun _ h hd => by
          cases h
          exact hρ _ hm' (hd.leDead hle))
        (fun _ h => by cases h; exact hU) hsp).mono_mode
        (fun _ h => by cases h; exact ⟨_, hm', hle⟩)
  | mutLoanRight hτ _ ih =>
      intro ℓ α₀ α promise₀ promise child hv₀ H _ _ _ hsp
      subst hτ
      simp only [BC.Value.MutBorrowSpine, BC.LftVar.toFree?_monadLift] at hsp
      rw [LftCtx.kill_eq_of_dead hsp.1] at ih
      exact (ih hv₀ H BC.ExtSubtypeMode.isShared_sharedStrict (fun _ h => by cases h)
        (fun _ h => by cases h) hsp.2).mono_mode (fun _ h => by cases h)
  | shrLoanRight hτ _ ih =>
      intro ℓ α₀ α promise₀ promise child hv₀ H hm hρ hρU hsp
      subst hτ
      exact ih hv₀ H hm hρ hρU hsp
  | resLoanDeadRight hτ _ _ _ _ ih =>
      intro ℓ α₀ α promise₀ promise child hv₀ H hm hρ hρU hsp
      subst hτ
      exact ih hv₀ H hm hρ hρU hsp
  | resBorrowRight hτ _ ih =>
      intro ℓ α₀ α promise₀ promise child hv₀ H hm hρ hρU _
      subst hτ
      rcases ih hv₀ H hm hρ hρU trivial with ⟨b, p, c, he, hC⟩ | ⟨_, _, _, _, he, _⟩
      · injection he with h₁ h₂ h₃
        rw [BC.LftVar.monadLift_inj] at h₁
        subst h₁ h₂ h₃
        exact .inr ⟨_, _, _, _, rfl, hC⟩
      · cases he
  | bot hτ _ =>
      intro ℓ α₀ α promise₀ promise child _ _ _ _ _ hsp
      subst hτ
      exact hsp.elim
  | lit hv | var hv | cyclicMutBorrow hv | cyclicMutBorrowExists hv | deadMutBorrow hv
  | deadMutBorrowExists hv | shrBorrow hv | deadShrBorrow hv | mutLoan hv | mutLoanExists hv
  | virtualMutLoan hv | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv
  | fakeMutLoanExists hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv
  | resBorrowExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv | activatedResBorrow hv
  | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv | cyclicResLoan hv
  | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv | ghost hv | box hv
  | tuple hv | fnPtr hv | botBot hv | botEnter hv | shrLoanLeft hv | adt hv | adtView hv
  | cons hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro ℓ α₀ α promise₀ promise child hv₀
      subst hv₀
      cases hv

/-- The content at a mutable-borrow target `&β^? mut (p | c)` with `β^?` and the mode live: in
    `shared-strict`, or in `shared-exists(x^?)` with `x^?` live, `Γ ⊢ x^? ≤ α₀` and `x^?` below the
    bounds. -/
theorem SharedSubtypeVTB.mutBorrow_content {D : BC.DeclCtx} {Δ : TyVarCtx}
    {U : List (Option Lifetime)} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {ℓ : LoanId}
    {α₀ : Lifetime} {α β : Option Lifetime} {promise₀ promise p c : BC.Value} {child : Value}
    (H : MutBorrowContentHypsB D Δ U Γ α₀ child) (hm : m.IsShared)
    (hρ : ∀ ρ, m = .sharedExists ρ → ¬ LftDead Γ ρ)
    (hρU : ∀ ρ, m = .sharedExists ρ → ∀ u ∈ U, LftLe Γ ρ u) (hβ : ¬ LftDead Γ β)
    (h : SharedSubtypeVTB D Δ U Γ m (.mutBorrow ℓ α₀ α promise₀ promise child)
      (.mutBorrow β p c)) :
    LftLe Γ β (some α₀) ∧ ∃ M, (M = .sharedStrict ∨ ∃ x, M = .sharedExists x ∧
        LftLe Γ x (some α₀) ∧ (∀ u ∈ U, LftLe Γ x u) ∧ ¬ LftDead Γ x) ∧
      SharedSubtypeVTB D Δ (some α₀ :: U) Γ M child c := by
  rcases h.mutBorrow_spine_content rfl H hm hρ hρU trivial with
    ⟨b, p', c', he, hbα, M, hM, hv⟩ | ⟨_, _, _, _, he, _⟩
  · simp only [BC.Value.shrCore] at he
    injection he with h₁ h₂ h₃
    rw [BC.LftVar.monadLift_inj] at h₁
    subst h₁ h₂ h₃
    refine ⟨hbα, M, ?_, hv⟩
    rcases hM with rfl | ⟨ρ, x, hmρ, rfl, hxα, hxU, hx⟩
    · exact .inl rfl
    · refine .inr ⟨x, rfl, hxα, hxU, fun hd => ?_⟩
      rcases hx with hx | hx
      · exact hρ ρ hmρ (hd.leDead hx)
      · exact hβ (hd.leDead hx)
  · simp only [BC.Value.shrCore] at he
    cases he

end BorrowCheck.LLBCA

end

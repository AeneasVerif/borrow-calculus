/-
  BorrowCheck.LLBCA.Proofs.Typing.MutBorrowContentB — the content of a bounded shared view of a
  mutable borrow by SharedSubtype-MutableBorrow-Exists, carried to the target content.

  SharedSubtype-MutableBorrow-Exists (bounded copy) sees the content `v_c` at an intermediate
  `τ''_c` in `cross(Γ, shared-exists(ρ^?), γ^?)` (bounds `α₀ :: U`), and relates the borrow types
  `&γ^? mut (τ''_p | τ''_c) ≤ &β^? mut (τ'_p | τ'_c)` by extended subtyping in `shared-exists(ρ^?)`.
  The BC premise is a chain of mutable/reserved-borrow core steps
  (`BC.ExtSubtype.mutBorrow_target_chain`); the content view is carried along it, lowered
  (SharedSubtype-Lower, bounded: the modes stay below `ρ^?`, itself below the bounds) to each
  content mode `cross(Γ, shared-exists(ρ^?), b^?)` and composed with each content step
  (SharedSubtype-Exists-Subsume; `SharedSubtypeVTB.trans` in `shared-strict`;
  `SharedSubtypeVTB.liftStrict` when a strict view meets a `shared-exists` step). The bounded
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

/-- Lean-only: the modes of the content view carried along the chain at a core of lifetime `b^?`:
    `shared-strict`, or `shared-exists(x^?)` with `Γ ⊢ x^? ≤ α₀`, `Γ ⊢ x^? ≤ ρ^?` and
    `Γ ⊢ ρ^? ≤ x^?` or `Γ ⊢ b^? ≤ x^?`. Proof-only. -/
def MutBorrowContentModeB (Γ : BC.LftCtx) (ρ : Option Lifetime) (α₀ : Lifetime)
    (b : Option Lifetime) (M : BC.ExtSubtypeMode) : Prop :=
  M = .sharedStrict ∨ ∃ x, M = .sharedExists x ∧ LftLe Γ x (some α₀) ∧ LftLe Γ x ρ ∧
    (LftLe Γ ρ x ∨ LftLe Γ b x)

/-- Lean-only: the content of a mutable-borrow core `&b^? mut (p | c)` (or of a reserved-borrow
    core `resBorrow(a, c, b, f)`) reached by the content view: `Γ ⊢ b^? ≤ α₀` and `v_c ⊑ c` in a
    mode of `MutBorrowContentModeB`, bounded by `U`. Proof-only. -/
def MutBorrowContentB (D : BC.DeclCtx) (Δ : TyVarCtx) (U : List (Option Lifetime)) (Γ : LftCtx)
    (ρ : Option Lifetime) (α₀ : Lifetime) (child : Value) (K : BC.Value) : Prop :=
  (∃ (b : Option Lifetime) (p c : BC.Value), K = .mutBorrow b p c ∧ LftLe Γ b (some α₀) ∧
      ∃ M, MutBorrowContentModeB Γ ρ α₀ b M ∧ SharedSubtypeVTB D Δ U Γ M child c) ∨
    ∃ (a b : Option Lifetime) (c f : BC.Value), K = .resBorrow a c b f ∧ LftLe Γ b (some α₀) ∧
      ∃ M, MutBorrowContentModeB Γ ρ α₀ b M ∧ SharedSubtypeVTB D Δ U Γ M child c

/-- Lean-only: the hypotheses under which the content view is carried along the chain.
    Proof-only. -/
structure MutBorrowContentHypsB (D : BC.DeclCtx) (Δ : TyVarCtx) (U : List (Option Lifetime))
    (Γ : LftCtx) (ρ : Option Lifetime) (α₀ : Lifetime) (child : Value) : Prop where
  hD : D.WellFormed
  hwc : ∃ (Γwf : LftCtx) (Αwf : BC.LftSet) (allow : Bool), child.WellFormed D Δ Γwf Αwf allow
  hsatU : Value.SatBelowModes Γ ∅ U child
  hsat : ∀ y, LftLe Γ y ρ → LftLe Γ y (some α₀) → Value.SatBelowMode Γ ∅ (.sharedExists y) child
  hρU : ∀ u ∈ U, LftLe Γ (some α₀) u ∨ LftLe Γ ρ u

section

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {U : List (Option Lifetime)} {Γ : LftCtx}
  {ρ : Option Lifetime} {α₀ : Lifetime} {child : Value}

/-- A content step in `shared-strict` at a lifetime `b'^? ≤ b^?`. -/
private theorem content_strict (H : MutBorrowContentHypsB D Δ U Γ ρ α₀ child)
    {b b' : Option Lifetime} {c c' : BC.Value} {M : BC.ExtSubtypeMode}
    (hM : MutBorrowContentModeB Γ ρ α₀ b M) (hv : SharedSubtypeVTB D Δ U Γ M child c)
    (hbb : LftLe Γ b' b)
    (hc : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict c c') :
    ∃ M', MutBorrowContentModeB Γ ρ α₀ b' M' ∧ SharedSubtypeVTB D Δ U Γ M' child c' := by
  rcases hM with rfl | ⟨x, rfl, hxα, hxρ, hx⟩
  · obtain ⟨Γwf, Αwf, allow, hwc⟩ := H.hwc
    exact ⟨_, .inl rfl, SharedSubtypeVTB.trans BC.ExtSubtypeMode.isShared_sharedStrict H.hD hwc
      Value.SatBelowMode.sharedStrict H.hsatU (fun _ h => by cases h) hv hc⟩
  · refine ⟨_, .inr ⟨x, rfl, hxα, hxρ, ?_⟩, .existsSubsume rfl hv
      (BC.ExtSubtype.strict_to_shared (BC.ExtSubtypeMode.isShared_sharedExists x) hc)⟩
    rcases hx with hx | hx
    · exact .inl hx
    · exact .inr (LftLe.trans hbb hx)

/-- A content step in `cross(Γ, shared-exists(ρ^?), b'^?)` at a lifetime `b'^? ≤ b^?`. -/
private theorem content_exists (H : MutBorrowContentHypsB D Δ U Γ ρ α₀ child)
    {b b' : Option Lifetime} {c c' : BC.Value} {M : BC.ExtSubtypeMode}
    (hM : MutBorrowContentModeB Γ ρ α₀ b M) (hv : SharedSubtypeVTB D Δ U Γ M child c)
    (hbb : LftLe Γ b' b) (hbα : LftLe Γ b (some α₀))
    (hc : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b')
      c c') :
    ∃ M', MutBorrowContentModeB Γ ρ α₀ b' M' ∧ SharedSubtypeVTB D Δ U Γ M' child c' := by
  -- the view brought to `shared-exists(y^?)`, `y` below the current mode and `ρ`
  have lift : ∀ {y : Option Lifetime}, LftLe Γ y ρ → LftLe Γ y (some α₀) →
      (∀ x, LftLe Γ ρ x ∨ LftLe Γ b x → LftLe Γ y x) →
      SharedSubtypeVTB D Δ U Γ (.sharedExists y) child c := by
    intro y hyρ hyα hlow
    rcases hM with rfl | ⟨x, rfl, hxα, hxρ, hx⟩
    · exact SharedSubtypeVTB.liftStrict Γ (BC.ExtSubtypeMode.isShared_sharedExists y)
        (H.hsat y hyρ hyα).shc hv
    · refine .lower rfl (hlow x hx) (fun u hu => ?_) hv
      rcases H.hρU u hu with h | h
      · exact LftLe.trans hxα h
      · exact LftLe.trans hxρ h
  have hb'α := LftLe.trans hbb hbα
  by_cases h₁ : LftLe Γ ρ b'
  · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b' = .sharedExists ρ := by
      simp [BC.ExtSubtypeMode.cross, h₁]
    rw [hx] at hc
    have hv' := lift (.refl rfl) (LftLe.trans h₁ hb'α) fun x hx => by
      rcases hx with hx | hx
      · exact hx
      · exact LftLe.trans h₁ (LftLe.trans hbb hx)
    exact ⟨_, .inr ⟨ρ, rfl, LftLe.trans h₁ hb'α, .refl rfl, .inl (.refl rfl)⟩,
      .existsSubsume rfl hv' hc⟩
  · by_cases h₂ : LftLe Γ b' ρ
    · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b' = .sharedExists b' := by
        simp [BC.ExtSubtypeMode.cross, h₁, h₂]
      rw [hx] at hc
      have hv' := lift h₂ hb'α fun x hx => by
        rcases hx with hx | hx
        · exact LftLe.trans h₂ hx
        · exact LftLe.trans hbb hx
      exact ⟨_, .inr ⟨b', rfl, hb'α, h₂, .inr (.refl rfl)⟩, .existsSubsume rfl hv' hc⟩
    · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) b' = .sharedStrict := by
        simp [BC.ExtSubtypeMode.cross, h₁, h₂]
      rw [hx] at hc
      exact content_strict H hM hv hbb hc

private theorem content_step (H : MutBorrowContentHypsB D Δ U Γ ρ α₀ child) {a b : BC.Value}
    (hs : BC.MutBorrowCoreStep D Δ.toBC Γ (.sharedExists ρ) a b)
    (ha : MutBorrowContentB D Δ U Γ ρ α₀ child a) : MutBorrowContentB D Δ U Γ ρ α₀ child b := by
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
      cases hmρ
      rcases ha with ⟨b₁, p₁, c₁, he, hbα, M, hM, hv⟩ | ⟨_, _, _, _, he, _⟩
      · injection he with h₁ h₂ h₃
        rw [BC.LftVar.monadLift_inj] at h₁
        subst h₁ h₂ h₃
        obtain ⟨M', hM', hv'⟩ := content_exists H hM hv hge hbα hc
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

theorem MutBorrowContentB.chain (H : MutBorrowContentHypsB D Δ U Γ ρ α₀ child)
    {a b : BC.Value} (hs : BC.MutBorrowCoreChain D Δ.toBC Γ (.sharedExists ρ) a b)
    (ha : MutBorrowContentB D Δ U Γ ρ α₀ child a) : MutBorrowContentB D Δ U Γ ρ α₀ child b := by
  induction hs with
  | refl => exact ha
  | tail _ hs ih => exact content_step H hs ih

end

/-- **The content of a bounded view by SharedSubtype-MutableBorrow-Exists at the target
    content** (Lean-only): with the premises `v_c ⊑ τ''_c` in `cross(Γ, shared-exists(ρ^?), γ^?)`
    and `&γ^? mut (τ''_p | τ''_c) ≤ &β^? mut (τ'_p | τ'_c)` in `shared-exists(ρ^?)`, `ρ^?` live,
    `v_c ⊑ τ'_c` in `shared-strict` or in some `shared-exists(x^?)` with `Γ ⊢ x^? ≤ α₀`,
    `Γ ⊢ x^? ≤ ρ^?`, and `x^?` live when `β^?` is. -/
theorem SharedSubtypeVTB.mutBorrowExists_content {D : BC.DeclCtx} {Δ : TyVarCtx}
    {U : List (Option Lifetime)} {Γ : LftCtx} {ρ : Option Lifetime} {α₀ : Lifetime}
    {γ β : Option Lifetime} {τ''_p τ''_c τ'_p τ'_c : BC.Value} {child : Value}
    (H : MutBorrowContentHypsB D Δ U Γ ρ α₀ child) (hρ : ¬ LftDead Γ ρ)
    (hβ : ¬ LftDead Γ β) (hγ : LftGe Γ (some α₀) γ)
    (hcur : SharedSubtypeVTB D Δ U Γ (BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ) child τ''_c)
    (hb : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ) (.mutBorrow γ τ''_p τ''_c)
      (.mutBorrow β τ'_p τ'_c)) :
    ∃ M, (M = .sharedStrict ∨ ∃ x, M = .sharedExists x ∧ LftLe Γ x (some α₀) ∧ LftLe Γ x ρ ∧
        ¬ LftDead Γ x) ∧ SharedSubtypeVTB D Δ U Γ M child τ'_c := by
  have hM₀ : MutBorrowContentModeB Γ ρ α₀ γ (BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ) := by
    by_cases h₁ : LftLe Γ ρ γ
    · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ = .sharedExists ρ := by
        simp [BC.ExtSubtypeMode.cross, h₁]
      rw [hx]
      exact .inr ⟨ρ, rfl, LftLe.trans h₁ hγ, .refl rfl, .inl (.refl rfl)⟩
    · by_cases h₂ : LftLe Γ γ ρ
      · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ = .sharedExists γ := by
          simp [BC.ExtSubtypeMode.cross, h₁, h₂]
        rw [hx]
        exact .inr ⟨γ, rfl, hγ, h₂, .inr (.refl rfl)⟩
      · have hx : BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ = .sharedStrict := by
          simp [BC.ExtSubtypeMode.cross, h₁, h₂]
        rw [hx]
        exact .inl rfl
  have hch := (BC.ExtSubtype.mutBorrow_target_chain hb (BC.ExtSubtypeMode.isShared_sharedExists ρ)
    (fun _ h => by cases h; exact hρ)).2
  rcases MutBorrowContentB.chain H hch (.inl ⟨_, _, _, rfl, hγ, _, hM₀, hcur⟩) with
    ⟨b, p, c, he, -, M, hM, hv⟩ | ⟨_, _, _, _, he, _⟩
  · injection he with h₁ h₂ h₃
    rw [BC.LftVar.monadLift_inj] at h₁
    subst h₁ h₂ h₃
    refine ⟨M, ?_, hv⟩
    rcases hM with rfl | ⟨x, rfl, hxα, hxρ, hx⟩
    · exact .inl rfl
    · refine .inr ⟨x, rfl, hxα, hxρ, fun hd => ?_⟩
      rcases hx with hx | hx
      · exact hρ (hd.leDead hx)
      · exact hβ (hd.leDead hx)
  · cases he

end BorrowCheck.LLBCA

end

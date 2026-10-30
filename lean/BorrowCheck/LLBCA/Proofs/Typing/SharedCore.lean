module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.ToBC
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBounded
public import BorrowCheck.LLBCA.Proofs.Typing.PinTrans
public import BorrowCheck.BC.Proofs.ExtRename
public import BorrowCheck.BC.Proofs.ExtMonoGen
public import BorrowCheck.BC.Proofs.SubtypingRename
public import BorrowCheck.BC.Proofs.FreshBelowExtend
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.SubstDead
public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.BC.Proofs.ExtModeLower

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The shared core of a well-formed value is below its BC conversion, in the
    pinned form of `Value.WellFormed`'s current views: the hidden lifetimes of the
    ADT values it contains may be bound (ExtSubtype-Cons-Adt). -/
theorem Value.sharedCore_toBC
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allow : Bool} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ Α allow) :
    Pin D Δ (.ext Γ) ∅ .sharedStrict (v.sharedCore D) v.toBC := by
  -- TODO(exadt-w3): recursion on `v` as before the existential-ADT feature, binding the
  -- hidden lifetimes `η⃗` of the ADT values (ExtSubtype-Cons-Adt) and the bindable sets
  -- of the pinned views of dead/cyclic mutable borrows; the components of tuples and
  -- constructors need a split `⟨Γ, X, ∅⟩ = ⊎ ⟨Γ, X_k, ∅⟩` of disjoint bindable sets.
  sorry

theorem Value.sharedCore_shared
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value)
    {Α : BC.LftSet} {allow : Bool} {m : BC.ExtSubtypeMode} (hw : v.WellFormed D Δ Γ Α allow)
    (hm : m.IsShared) (hD : D.WellFormed := by assumption) :
    SharedSubtypeVT D Δ Γ m v (v.sharedCore D) := by
  have hstrict : m.strict.IsShared := by
    rw [hm.strict_eq]
    exact Or.inl rfl
  cases v with
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.sharedCore]
      obtain ⟨-, -, n, C, τs', τ', hτ⟩ := hw.fnPtr_pin
      exact .fnPtr rfl hτ (BC.ExtSubtype.refl_ext _)
  | lit q l =>
      cases q with
      | none =>
          simp only [Value.sharedCore]
          exact .lit rfl rfl (BC.ExtSubtype.refl_ext _)
      | some tag =>
          rcases tag with ⟨s, vis⟩
          simp only [Value.sharedCore]
          exact .symbolicSubtype rfl rfl (.lit rfl rfl (BC.ExtSubtype.refl_ext _))
  | var a child =>
      simp only [Value.sharedCore]
      obtain ⟨τ, ht, hrest⟩ := hw
      exact .var rfl rfl ⟨τ, ht⟩
  | box child =>
      exact .box rfl (by simp only [Value.sharedCore]) (child.sharedCore_shared D Δ Γ hw hm)
  | tuple vs =>
      simp only [Value.sharedCore]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using
        vs[i].sharedCore_shared D Δ Γ (Values.WellFormed.get hw i hi) hm
  | mutBorrow ℓ a₀ α p₀ p child =>
      exact .mutBorrow rfl (by simp only [Value.sharedCore]; rfl) (BC.LftLe.refl rfl)
        (BC.ExtSubtype.refl_ext _) (child.sharedCore_shared D Δ Γ hw.2.2.2.1 hstrict)
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c child =>
      exact .cyclicMutBorrow rfl (by simp only [Value.sharedCore]) (BC.LftLe.refl rfl)
        (BC.ExtSubtype.refl_ext _) (Pin.refl _)
  | shrBorrow ℓ a₀ initial α current =>
      exact .shrBorrow rfl (by simp only [Value.sharedCore]; rfl) (BC.LftLe.refl rfl)
        (BC.ExtSubtype.refl_ext _)
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      exact .deadMutBorrow rfl (by simp only [Value.sharedCore]) (BC.LftLe.refl rfl)
        (BC.ExtSubtype.refl_ext _) (Pin.refl _)
  | deadShrBorrow α τ₀ τ =>
      exact .deadShrBorrow rfl (by simp only [Value.sharedCore]) (BC.LftLe.refl rfl)
        (BC.ExtSubtype.refl_ext _)
  | virtualMutLoan a₀ a child f ts =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.virtualMutLoanSkip rfl (child.sharedCore_shared D Δ Γ hw.1 hm)
  | fakeMutLoan α child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.fakeMutLoanSkip rfl (child.sharedCore_shared D Δ Γ hw hm)
  | shrLoan vis ℓ α child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.shrLoanLeft rfl (child.sharedCore_shared D Δ Γ hw.2 hm)
  | mutLoan vis ℓ a₀ a f ts =>
      simp only [Value.sharedCore]
      exact .mutLoan rfl (BC.LftLe.refl rfl) List.mem_cons_self (BC.ExtSubtype.refl_ext _)
  | cyclicMutLoan vis ℓ Α_c α f ts =>
      exact .cyclicMutLoan (β := none) rfl List.mem_cons_self
        (.of_ext (.mutLoanDeadLeft rfl (by simp only [Value.sharedCore]) hm.ne_fnptr .empty
          (BC.ExtSubtype.refl_ext _)))
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      simp only [Value.sharedCore]
      exact .resBorrow rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) List.mem_cons_self
        (BC.ExtSubtype.refl_ext _) (BC.ExtSubtype.refl_ext _)
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      simp only [Value.sharedCore]
      exact .resLoan rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) (BC.Compat.refl rfl)
        (child.sharedCore_shared D Δ Γ hw.2.2.2.1 hstrict) List.mem_cons_self
        (BC.ExtSubtype.refl_ext _)
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      exact .cyclicResBorrow rfl (by simp only [Value.sharedCore]; rfl) (BC.LftLe.refl rfl)
        List.mem_cons_self (BC.ExtSubtype.refl_ext _) (BC.ExtSubtype.refl_ext _)
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      simp only [Value.sharedCore]
      exact .cyclicResLoan rfl (BC.LftLe.refl rfl) List.mem_cons_self (BC.ExtSubtype.refl_ext _)
  | activatedResLoan α p c β f child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.activatedResLoanSkip rfl (child.sharedCore_shared D Δ Γ hw.2.2.1 hm)
  | activatedResBorrow α p β f child =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.activatedResBorrowSkip rfl (child.sharedCore_shared D Δ Γ hw.2.1 hm)
  | ghost child ηs =>
      simpa only [Value.sharedCore] using
        SharedSubtypeVT.ghost rfl (child.sharedCore_shared D Δ Γ hw hm)
  | adt T n cons as args vs ηs =>
      simp only [Value.sharedCore]
      refine .cons rfl rfl rfl (fun _ _ => .refl rfl)
        (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using
        vs[i].sharedCore_shared D Δ Γ (Values.WellFormed.get hw.2.1 i hi) hm
  | bot child τ =>
      cases child with
      | none => exact .botBot rfl (by simp only [Value.sharedCore]) (.refl rfl)
      | some child =>
          simpa only [Value.sharedCore] using
            SharedSubtypeVT.botEnter rfl (child.sharedCore_shared D Δ Γ hw.2.2.1 hm)
  | ifThenElse s b child τ_i_0 τ =>
      have hi := child.sharedCore_shared D Δ Γ hw.1 hm
      cases b with
      | false =>
          simp only [Value.sharedCore, Bool.false_eq_true, if_false]
          exact .ifThenElseFalse rfl rfl (pinned_refl _) hi
      | true =>
          simp only [Value.sharedCore, if_true]
          exact .ifThenElseTrue rfl rfl hi (pinned_refl _)
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega


private theorem sharedCore_map_live {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), (vs[i].sharedCore D).AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ (vs.map (Value.sharedCore D)) := by
  intro τ hτ
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  rw [List.length_map] at hi
  simpa only [List.getElem_map] using h i hi

theorem Value.sharedCore_allLive {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : (v.sharedCore D).AllValidLifetimes Γ := by
  rw [Value.sharedCore.eq_def]
  cases v with
  | fnPtr f τs τ_fn τ_fn_0 =>
      exact h.2.2
  | lit q lv =>
      cases q with
      | none => exact .lit rfl
      | some tag => cases tag; exact .symbolic rfl
  | var => exact .var rfl
  | box child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_box.mpr (child.sharedCore_allLive h)
  | tuple vs =>
      dsimp only
      exact BC.Value.AllValidLifetimes_tuple.mpr (sharedCore_map_live (fun i hi =>
        (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h i hi)))
  | mutBorrow ℓ a₀ α p₀ p child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr
        ⟨by simpa using h.1, h.2.2.1, child.sharedCore_allLive h.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr ⟨by simpa using h.1, h.2.2.1, h.2.2.2.2.1⟩
  | shrBorrow ℓ a₀ initial α current =>
      dsimp only
      exact BC.Value.AllValidLifetimes_shrBorrow.mpr ⟨by simpa using h.1, h.2.1⟩
  | mutLoan vis ℓ a₀ a f ts =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutLoan.mpr ⟨by simpa using h.1, h.2.2.1⟩
  | cyclicMutLoan vis ℓ Α_c α f ts => exact h.2.2.1
  | virtualMutLoan a₀ a child f ts => exact child.sharedCore_allLive h.2.2.1
  | fakeMutLoan α child | shrLoan vis ℓ α child => exact child.sharedCore_allLive h.2
  | deadMutBorrow α τ_p_0 p τ_c_0 c =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr ⟨by simpa using h.1, h.2.1, h.2.2.2.1⟩
  | deadShrBorrow α τ₀ τ =>
      dsimp only
      exact BC.Value.AllValidLifetimes_shrBorrow.mpr ⟨by simpa using h.1, h.2.1⟩
  | resBorrow res_b ℓ a₀ a p ts b₀ β f₀ f =>
      dsimp only
      exact BC.Value.AllValidLifetimes_resBorrow.mpr
        ⟨by simpa using h.1, by simpa using h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  | resLoan res ℓ a₀ α p child vis b₀ β f ts =>
      dsimp only
      exact BC.Value.AllValidLifetimes_resLoan.mpr
        ⟨by simpa using h.1, by simpa using h.2.2.1, h.2.2.2.2.2.1,
          child.sharedCore_allLive h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutBorrow.mpr
        ⟨by simpa using h.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
  | cyclicResLoan vis ℓ Α_c b₀ β f ts child =>
      dsimp only
      exact BC.Value.AllValidLifetimes_mutLoan.mpr ⟨by simpa using h.1, h.2.2.2.2.1⟩
  | activatedResLoan α p c β f child | activatedResBorrow α p β f child =>
      exact child.sharedCore_allLive h.2.2.1
  | ghost child ηs =>
      exact child.sharedCore_allLive h
  | adt T n cons as args vs ηs =>
      cases as with
      | none =>
          dsimp only
          exact BC.Value.AllValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.1 i hi)))
      | some as =>
          dsimp only
          exact BC.Value.AllValidLifetimes_cons.mpr (sharedCore_map_live (fun i hi =>
            (vs[i]).sharedCore_allLive (Values.AllValidLifetimes.get h.2.2.1 i hi)))
  | bot child τ =>
      cases child with
      | none => exact .bot rfl
      | some child => exact child.sharedCore_allLive h
  | ifThenElse s b child τ_i_0 τ =>
      have hi := child.sharedCore_allLive (D := D) h.1
      cases b with
      | false =>
          simp only [Bool.false_eq_true, if_false]
          exact BC.Value.AllValidLifetimes_ifThenElse.mpr ⟨h.2.1, hi⟩
      | true =>
          simp only [if_true]
          exact BC.Value.AllValidLifetimes_ifThenElse.mpr ⟨hi, h.2.1⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

/-- The transparent child of a wrapper whose shared core is the core of that
    child: retained values of virtual, fake and shared loans,
    activated reservations and hidden bottoms. -/
def Value.coreChild : Value → Option Value
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .shrLoan _ _ _ c => some c
  | .activatedResLoan _ _ _ _ _ c _ | .activatedResBorrow _ _ _ _ c => some c
  | .bot (some c) _ => some c
  | _ => none

theorem Value.coreChild_sharedCore {v c : Value} (h : v.coreChild = some c) :
    (v.sharedCore D) = (c.sharedCore D) := by
  unfold Value.coreChild at h
  split at h
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h; simp only [Value.sharedCore]
  next => cases h

/-- The child of a transparent wrapper is well formed. -/
theorem Value.coreChild_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v c : Value}
    (h : v.coreChild = some c) (hw : v.WellFormed D Δ Γ Α allow) :
    ∃ Α' allow', c.WellFormed D Δ Γ Α' allow' := by
  unfold Value.coreChild at h
  split at h
  next => cases h; exact ⟨_, _, hw.1⟩
  next => cases h; exact ⟨_, _, hw⟩
  next => cases h; exact ⟨_, _, hw.2⟩
  next => cases h; exact ⟨_, _, hw.2.2.1⟩
  next => cases h; exact ⟨_, _, hw.2.1⟩
  next => cases h; exact ⟨_, _, hw.2.2.1⟩
  next => cases h

/-- Every shared view of a value well formed in a smaller context is bounded
    by its shared core, in the pinned form of `Value.sharedCore_toBC`. -/
theorem SharedSubtypeVT.toSharedCore_le
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ m v τ) (hm : m.IsShared)
    (hD : D.WellFormed) {Γ₀ : LftCtx} {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ₀ Α allow) (hΓ : BC.Ctx.Le Γ₀ Γ) :
    Pin D Δ (.ext Γ) ∅ m (v.sharedCore D) τ := by
  -- TODO(exadt-w3): induction on `h` as before the existential-ADT feature, binding the
  -- hidden lifetimes of the ADT values (SharedSubtype-Adt instantiates the existentials
  -- with `η⃗`, ExtSubtype-Cons-Adt binds them), composing with the pinned views of
  -- dead/cyclic mutable borrows, and splitting the bindable set among tuple and
  -- constructor components; the `-Exists`/`-View` rules are the rules of the same
  -- names of extended subtyping.
  sorry

/-- Every shared view of a well-formed value is bounded by its shared core. -/
theorem SharedSubtypeVT.toSharedCore
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ m v τ) (hm : m.IsShared)
    (hD : D.WellFormed) {Α : BC.LftSet} {allow : Bool}
    (hw : v.WellFormed D Δ Γ Α allow) :
    Pin D Δ (.ext Γ) ∅ m (v.sharedCore D) τ :=
  h.toSharedCore_le hm hD hw (.refl _)

/-- One step of a pinned relation in the crossing mode of a dead lifetime `γ^?`, lifted under
    `&γ^? mut (τ_p | ·)` by ExtSubtype-MutableBorrow-Exists. The lifted step needs `γ^?` not to
    be bindable; when the step binds `γ^?`, it is renamed (along the swap of `γ^?` with a fresh
    lifetime `γ'`) to bind `γ'` instead, and the renamed endpoints are related to the original
    ones as images at equivalent (dead) lifetimes. -/
theorem mutBorrowExists_lift_raw {D : BC.DeclCtx}
    (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {ρ γ : Option Lifetime} {τ_p a b : BC.Value}
    {X : Finset Lifetime} (hγdead : BC.LftDead Γ₀ γ) (hwa : a.WellFormed D Δ.toBC)
    (h : BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ ∅
      (BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ) γ) a b) :
    Relation.ReflTransGen (fun x y => ∃ Y : Finset Lifetime,
      BC.ExtSubtype D Δ.toBC ⟨Γ₀, Y, ∅⟩ ∅ (.sharedExists ρ) x y)
      (.mutBorrow γ τ_p a) (.mutBorrow γ τ_p b) := by
  have hlift : ∀ (Y : Finset Lifetime) (a' b' : BC.Value),
      BC.ExtLftCtx.NotForbidden ⟨Γ₀, Y, ∅⟩ γ →
      BC.ExtSubtype D Δ.toBC ⟨Γ₀, Y, ∅⟩ ∅
        (BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ) γ) a' b' →
      Relation.ReflTransGen (fun x y => ∃ Y : Finset Lifetime,
        BC.ExtSubtype D Δ.toBC ⟨Γ₀, Y, ∅⟩ ∅ (.sharedExists ρ) x y)
        (.mutBorrow γ τ_p a') (.mutBorrow γ τ_p b') := by
    intro Y a' b' hnf hab
    exact Relation.ReflTransGen.single ⟨Y, BC.ExtSubtype.mutBorrowExists rfl rfl rfl
      (BC.LftLe.refl rfl) ⟨hnf, hnf⟩ (BC.Compat.refl rfl)
      (by rw [BC.LftSet.filterLe_empty]; exact hab)⟩
  have hnf0 : ∀ α : Option Lifetime, BC.ExtLftCtx.NotForbidden ⟨Γ₀, ∅, ∅⟩ α := by
    intro α x _ hx
    simp [BC.ExtLftCtx.forbidden] at hx
  rcases γ with _ | g
  case none =>
    exact hlift X a b (fun _ hx => by cases hx) h
  case some =>
    by_cases hgX : g ∉ X
    case pos =>
      refine hlift X a b (fun x hx => ?_) h
      cases hx
      simpa [BC.ExtLftCtx.forbidden] using hgX
    case neg =>
      have hgdead : g ∉ Γ₀.live := by
        cases hγdead with
        | mem hn => exact hn
      obtain ⟨g', hg'⟩ := BC.Lifetime.exists_fresh (Γ₀.lifetimes ∪ X ∪ {g} ∪ ρ.toFinset)
      simp only [Finset.mem_union, Finset.mem_singleton, Option.mem_toFinset, not_or] at hg'
      obtain ⟨⟨⟨hg'Γ, hg'X⟩, hg'g⟩, hg'ρ⟩ := hg'
      have hg'dead : g' ∉ Γ₀.live := fun h => hg'Γ ((Γ₀.mem_lifetimes_iff_live).mpr h)
      let σ : Equiv.Perm Lifetime := Equiv.swap g g'
      have hσeq : ∀ x : Lifetime, BC.LftEq Γ₀ (some (σ x)) (some x) := by
        intro x
        by_cases hx : x = g
        case pos =>
          subst hx
          have : σ x = g' := Equiv.swap_apply_left _ _
          rw [this]
          exact ⟨.deadLe (.mem hg'dead), .deadLe (.mem hgdead)⟩
        case neg =>
          by_cases hx' : x = g'
          case pos =>
            subst hx'
            have : σ x = g := Equiv.swap_apply_right _ _
            rw [this]
            exact ⟨.deadLe (.mem hgdead), .deadLe (.mem hg'dead)⟩
          case neg =>
            have : σ x = x := Equiv.swap_apply_of_ne_of_ne hx hx'
            rw [this]
            exact ⟨.refl rfl, .refl rfl⟩
      have hσΓ : BC.LftCtx.substLifetimes σ Γ₀ = Γ₀ := by
        refine BC.LftCtx.substLifetimes_eq_self σ (fun x hx => ?_)
        have hxl := (Γ₀.mem_lifetimes_iff_live).mp hx
        have hxg : x ≠ g := fun h => hgdead (h ▸ hxl)
        have hxg' : x ≠ g' := fun h => hg'dead (h ▸ hxl)
        exact Equiv.swap_apply_of_ne_of_ne hxg hxg'
      have hgσX : g ∉ X.image σ := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro y hy hyg
        have : y = g' := by
          have := congrArg σ hyg
          rw [Equiv.swap_apply_self] at this
          rw [this]
          exact Equiv.swap_apply_left _ _
        exact hg'X (this ▸ hy)
      have hsw := (BC.ExtSubtype.substLifetimes σ).1 h
      simp only [BC.ExtLftCtx.substLifetimes, hσΓ, Finset.image_empty] at hsw
      have hwb : b.WellFormed D Δ.toBC := h.wf_fwd hD hwa
      have hwa' : (a.substLifetimes σ).WellFormed D Δ.toBC :=
        BC.Value.WellFormed.substLifetimesR σ hwa
      have hwb' : (b.substLifetimes σ).WellFormed D Δ.toBC :=
        BC.Value.WellFormed.substLifetimesR σ hwb
      have hmid : BC.ExtSubtype D Δ.toBC ⟨Γ₀, X.image σ, ∅⟩ ∅
          (BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ) (some g))
          (a.substLifetimes σ) (b.substLifetimes σ) := by
        have hcases : ∀ r, BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ) (some g) =
            .sharedExists r → r = ρ ∨ r = some g := by
          intro r hr
          simp only [BC.ExtSubtypeMode.cross] at hr
          by_cases h₁ : BC.LftLe Γ₀ ρ (some g)
          case pos =>
            rw [if_pos h₁] at hr
            injection hr with hr
            exact Or.inl hr.symm
          case neg =>
            rw [if_neg h₁] at hr
            by_cases h₂ : BC.LftLe Γ₀ (some g) ρ
            case pos =>
              rw [if_pos h₂] at hr
              injection hr with hr
              exact Or.inr hr.symm
            case neg =>
              rw [if_neg h₂] at hr
              cases hr
        generalize hM : BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ) (some g) = M
          at hsw hcases ⊢
        cases M with
        | regular =>
            simp only [BC.ExtSubtypeMode.substLifetimes] at hsw
            exact hsw
        | fnptr =>
            simp only [BC.ExtSubtypeMode.substLifetimes] at hsw
            exact hsw
        | sharedStrict =>
            simp only [BC.ExtSubtypeMode.substLifetimes] at hsw
            exact hsw
        | sharedExists r =>
            have hr : r.map σ = r ∨ r = some g := by
              rcases hcases r rfl with rfl | rfl
              case inl =>
                rcases r with _ | x
                case none => exact Or.inl rfl
                case some =>
                  by_cases hxg : x = g
                  case pos => exact Or.inr (hxg ▸ rfl)
                  case neg =>
                    have hxg' : x ≠ g' := fun h => hg'ρ (h ▸ rfl)
                    exact Or.inl (by
                      simp only [Option.map_some]
                      exact congrArg some (Equiv.swap_apply_of_ne_of_ne hxg hxg'))
              case inr => exact Or.inr rfl
            rcases hr with hr | rfl
            case inl =>
              simp only [BC.ExtSubtypeMode.substLifetimes, hr] at hsw
              exact hsw
            case inr =>
              simp only [BC.ExtSubtypeMode.substLifetimes, Option.map_some] at hsw
              refine (BC.ExtSubtype.mono_gen_rp.1 hsw hD hwa' hwb' ⟨Γ₀, X.image σ, ∅⟩ ∅
                (.sharedExists (some g)) ⟨BC.Ctx.Le.refl _, subset_rfl, subset_rfl,
                  subset_rfl, fun x _ hx => by simp at hx⟩
                (Or.inl (BC.ExtSubtypeMode.isShared_sharedExists _))
                (fun x hx => by simp at hx)
                (Or.inr (Or.inr ⟨_, _, rfl, rfl, hσeq g⟩)) ?_).1
              intro r hr x hx
              injection hr with hr
              subst hr
              cases hx
              simpa [BC.ExtLftCtx.forbidden] using hgσX
      have hequiv : ∀ (t : BC.Value), BC.ExtLftCtx.EquivOn ⟨Γ₀, ∅, ∅⟩ t.lifetimes
          (fun x => x) (Option.map σ) := by
        intro t x hx
        refine ⟨?_, hnf0 _, hnf0 _⟩
        rcases hx with rfl | ⟨y, -, rfl⟩
        case inl => exact ⟨.refl rfl, .refl rfl⟩
        case inr => exact ⟨(hσeq y).2, (hσeq y).1⟩
      have hleft : BC.ExtSubtype D Δ.toBC ⟨Γ₀, ∅, ∅⟩ ∅
          (BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ) (some g)) a (a.substLifetimes σ) := by
        have := BC.ExtSubtype.of_mapOpt_equiv hD a hwa ⟨Γ₀, ∅, ∅⟩ ∅
          (BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ) (some g)) _ _ rfl (hequiv a)
        rwa [BC.Value.mapOptLifetimes_id, ← BC.Value.substLifetimes_eq_mapOpt] at this
      have hright : BC.ExtSubtype D Δ.toBC ⟨Γ₀, ∅, ∅⟩ ∅
          (BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ) (some g)) (b.substLifetimes σ) b := by
        have := BC.ExtSubtype.of_mapOpt_equiv hD b hwb ⟨Γ₀, ∅, ∅⟩ ∅
          (BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ) (some g)) _ _ rfl
          ((hequiv b).symm)
        rwa [BC.Value.mapOptLifetimes_id, ← BC.Value.substLifetimes_eq_mapOpt] at this
      have hnfσ : BC.ExtLftCtx.NotForbidden ⟨Γ₀, X.image σ, ∅⟩ (some g) := by
        intro x hx
        cases hx
        simpa [BC.ExtLftCtx.forbidden] using hgσX
      exact ((hlift ∅ _ _ (hnf0 _) hleft).trans (hlift _ _ _ hnfσ hmid)).trans
        (hlift ∅ _ _ (hnf0 _) hright)


/-- **Lowering a pinned step that binds the dead target lifetime**: a step in a shared mode
    in `⟨Γ₀, X, ∅⟩` with `g ∈ X` dead is, up to renaming `g` (swapped with a fresh dead
    lifetime), a step in `shared-exists(g)` binding the renamed set, between endpoints related
    to the original ones by steps binding nothing (images at equivalent dead lifetimes,
    `ExtSubtype.of_mapOpt_equiv`). -/
theorem ExtSubtype.lower_dead_rebind {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {m : BC.ExtSubtypeMode} {g : Lifetime} {a b : BC.Value}
    {X : Finset Lifetime} (hm : m.IsShared) (hgdead : g ∉ Γ₀.live)
    (hwa : a.WellFormed D Δ.toBC)
    (h : BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ ∅ m a b) :
    ∃ (a' b' : BC.Value) (Y : Finset Lifetime),
      BC.ExtSubtype D Δ.toBC ⟨Γ₀, ∅, ∅⟩ ∅ (.sharedExists (some g)) a a' ∧
      BC.ExtSubtype D Δ.toBC ⟨Γ₀, Y, ∅⟩ ∅ (.sharedExists (some g)) a' b' ∧
      BC.ExtSubtype D Δ.toBC ⟨Γ₀, ∅, ∅⟩ ∅ (.sharedExists (some g)) b' b ∧
      a'.WellFormed D Δ.toBC ∧ b'.WellFormed D Δ.toBC := by
  have hnf0 : ∀ α : Option Lifetime, BC.ExtLftCtx.NotForbidden ⟨Γ₀, ∅, ∅⟩ α := by
    intro α x _ hx
    simp [BC.ExtLftCtx.forbidden] at hx
  obtain ⟨g', hg'⟩ := BC.Lifetime.exists_fresh (Γ₀.lifetimes ∪ X ∪ {g})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hg'
  obtain ⟨⟨hg'Γ, hg'X⟩, hg'g⟩ := hg'
  have hg'dead : g' ∉ Γ₀.live := fun h => hg'Γ ((Γ₀.mem_lifetimes_iff_live).mpr h)
  let σ : Equiv.Perm Lifetime := Equiv.swap g g'
  have hσeq : ∀ x : Lifetime, BC.LftEq Γ₀ (some (σ x)) (some x) := by
    intro x
    by_cases hx : x = g
    case pos =>
      subst hx
      have : σ x = g' := Equiv.swap_apply_left _ _
      rw [this]
      exact ⟨.deadLe (.mem hg'dead), .deadLe (.mem hgdead)⟩
    case neg =>
      by_cases hx' : x = g'
      case pos =>
        subst hx'
        have : σ x = g := Equiv.swap_apply_right _ _
        rw [this]
        exact ⟨.deadLe (.mem hgdead), .deadLe (.mem hg'dead)⟩
      case neg =>
        have : σ x = x := Equiv.swap_apply_of_ne_of_ne hx hx'
        rw [this]
        exact ⟨.refl rfl, .refl rfl⟩
  have hσΓ : BC.LftCtx.substLifetimes σ Γ₀ = Γ₀ := by
    refine BC.LftCtx.substLifetimes_eq_self σ (fun x hx => ?_)
    have hxl := (Γ₀.mem_lifetimes_iff_live).mp hx
    have hxg : x ≠ g := fun h => hgdead (h ▸ hxl)
    have hxg' : x ≠ g' := fun h => hg'dead (h ▸ hxl)
    exact Equiv.swap_apply_of_ne_of_ne hxg hxg'
  have hgσX : g ∉ X.image σ := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro y hy hyg
    have : y = g' := by
      have := congrArg σ hyg
      rw [Equiv.swap_apply_self] at this
      rw [this]
      exact Equiv.swap_apply_left _ _
    exact hg'X (this ▸ hy)
  have hsw := (BC.ExtSubtype.substLifetimes σ).1 h
  simp only [BC.ExtLftCtx.substLifetimes, hσΓ, Finset.image_empty] at hsw
  have hmσ : (m.substLifetimes σ).IsShared := by
    rcases hm with rfl | ⟨μ, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  have hnfσ : BC.ExtLftCtx.NotForbidden ⟨Γ₀, X.image σ, ∅⟩ (some g) := by
    intro x hx
    cases hx
    simpa [BC.ExtLftCtx.forbidden] using hgσX
  have hwb : b.WellFormed D Δ.toBC := h.wf_fwd hD hwa
  have hequiv : ∀ (t : BC.Value), BC.ExtLftCtx.EquivOn ⟨Γ₀, ∅, ∅⟩ t.lifetimes
      (fun x => x) (Option.map σ) := by
    intro t x hx
    refine ⟨?_, hnf0 _, hnf0 _⟩
    rcases hx with rfl | ⟨y, -, rfl⟩
    case inl => exact ⟨.refl rfl, .refl rfl⟩
    case inr => exact ⟨(hσeq y).2, (hσeq y).1⟩
  refine ⟨a.substLifetimes σ, b.substLifetimes σ, X.image σ, ?_,
    hsw.lower_dead hmσ (.mem hgdead) hnfσ, ?_,
    BC.Value.WellFormed.substLifetimesR σ hwa, BC.Value.WellFormed.substLifetimesR σ hwb⟩
  · have := BC.ExtSubtype.of_mapOpt_equiv hD a hwa ⟨Γ₀, ∅, ∅⟩ ∅
      (.sharedExists (some g)) _ _ rfl (hequiv a)
    rwa [BC.Value.mapOptLifetimes_id, ← BC.Value.substLifetimes_eq_mapOpt] at this
  · have := BC.ExtSubtype.of_mapOpt_equiv hD b hwb ⟨Γ₀, ∅, ∅⟩ ∅
      (.sharedExists (some g)) _ _ rfl ((hequiv b).symm)
    rwa [BC.Value.mapOptLifetimes_id, ← BC.Value.substLifetimes_eq_mapOpt] at this

/-- Steps in mode `shared-exists(ρ)` binding some `Y` in `⟨Θ, Y, ∅⟩`, for `Θ` the alias context
    of some aliases over `ext(Γ)`, are steps of an alias chain over `ext(Γ)` in a mode
    condition admitting `shared-exists(ρ)`. -/
theorem rawExists_toStepM {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Θ : BC.LftCtx}
    {fs κs : List Lifetime} (hΘ : Θ = Pin.aliasLft Γ fs κs) {ρ : Option Lifetime}
    {M : BC.ExtSubtypeMode → Prop} (hM : M (.sharedExists ρ)) {a b : BC.Value}
    (h : Relation.ReflTransGen (fun x y => ∃ Y : Finset Lifetime,
      BC.ExtSubtype D Δ.toBC ⟨Θ, Y, ∅⟩ ∅ (.sharedExists ρ) x y) a b) :
    Relation.ReflTransGen (Pin.StepM D Δ (.ext Γ) (Pin.aliasCtx (.ext Γ) fs κs) ∅ M) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨Y, hY⟩ := hs
    exact ih.tail ⟨Y, _, hM, by rw [Pin.ext_ctx, ← hΘ]; exact hY⟩

/-- One step of a pinned relation in the crossing mode of a dead lifetime `γ^?`, lifted under
    `&γ^? mut (τ_p | ·)` by ExtSubtype-MutableBorrow-Exists (`mutBorrowExists_lift_raw`). -/
theorem PinB.mutBorrowExists_lift_step {U : List (Option Lifetime)} {D : BC.DeclCtx}
    (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {ρ γ : Option Lifetime} {τ_p a b : BC.Value}
    {X : Finset Lifetime} (hγdead : BC.LftDead Γ₀ γ) (hwa : a.WellFormed D Δ.toBC)
    (h : BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ ∅
      (BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ) γ) a b) :
    PinB U D Δ (.ext Γ₀) ∅ (.sharedExists ρ) (.mutBorrow γ τ_p a) (.mutBorrow γ τ_p b) :=
  ⟨[], [], Pin.Aliases.nil _ _ _, rawExists_toStepM (Pin.aliasLft_nil Γ₀).symm (Or.inl rfl)
    (mutBorrowExists_lift_raw hD hγdead hwa h)⟩

/-- `PinB.mutBorrowExists_lift_step` as an unbounded pinned relation. -/
theorem Pin.mutBorrowExists_lift_step {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {ρ γ : Option Lifetime} {τ_p a b : BC.Value}
    {X : Finset Lifetime} (hγdead : BC.LftDead Γ₀ γ) (hwa : a.WellFormed D Δ.toBC)
    (h : BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ ∅
      (BC.ExtSubtypeMode.cross Γ₀ (.sharedExists ρ) γ) a b) :
    Pin D Δ (.ext Γ₀) ∅ (.sharedExists ρ) (.mutBorrow γ τ_p a) (.mutBorrow γ τ_p b) :=
  (PinB.mutBorrowExists_lift_step (U := []) hD hγdead hwa h).toPin

/-- A pinned chain on the current views of a mutable borrow climbing from the dead
    lifetime `∅` to a dead crossing lifetime `γ^?` (ExtSubtype-MutableBorrow-Exists at each
    step, the first one also changing the promise to a compatible one). A step binding `γ^?`
    is first renamed to bind a fresh lifetime (`Pin.mutBorrowExists_lift_step`). -/
theorem Chain.mutBorrowExists_liftB {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ρ γ : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    (hD : D.WellFormed) (hw : τ_c_0.WellFormed D Δ.toBC)
    (hcompat : BC.Compat D τ_p_0 τ_p) (hγdead : BC.LftDead Γ γ)
    (h : Pin D Δ (.ext Γ) ∅
      (BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ) τ_c_0 τ_c) :
    PinB U D Δ (.ext Γ) ∅ (.sharedExists ρ)
      (.mutBorrow none τ_p_0 τ_c_0) (.mutBorrow γ τ_p τ_c) := by
  obtain ⟨fs, κs, hA, hS, hc⟩ := Pin.rename_away h
    (τ_p_0.allLifetimes ∪ τ_p.allLifetimes ∪ γ.toFinset ∪ ρ.toFinset)
  have hfs : ∀ f ∈ fs, f ∉ Γ.toLftCtx.lifetimes ∧ f ∉ τ_c_0.allLifetimes ∧
      f ∉ τ_c.allLifetimes ∧ f ∉ τ_p_0.allLifetimes ∧ f ∉ τ_p.allLifetimes ∧
      γ ≠ some f ∧ ρ ≠ some f := by
    intro f hf
    have h1 := hA.2.2.1 f hf
    have h2 := hS f hf
    rw [BC.ExtLftCtx.lifetimes_ext] at h1
    simp only [Finset.mem_union, Option.mem_toFinset, not_or] at h1 h2
    exact ⟨h1.1.1, h1.1.2, h1.2, h2.1.1.1, h2.1.1.2, fun he => h2.1.2 (by simp [he]),
      fun he => h2.2 (by simp [he])⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = Pin.aliasLft Γ.toLftCtx fs κs := ⟨_, rfl⟩
  have hlive : ∀ x, x ∈ Θ.live ↔ x ∈ Γ.toLftCtx.live ∨ x ∈ fs := by
    intro x
    rw [hΘ, Pin.aliasLft_live (Γ₀ := Γ.toLftCtx) (fs := fs) hA.2.2.2, Finset.mem_union,
      List.mem_toFinset]
  have hdeadIff : ∀ o : Option Lifetime, (∀ f ∈ fs, o ≠ some f) →
      (BC.LftDead Θ o ↔ BC.LftDead Γ.toLftCtx o) := by
    intro o ho
    rcases o with _ | x
    · exact ⟨fun _ => .empty, fun _ => .empty⟩
    · have hx : x ∉ fs := fun hm => ho x hm rfl
      constructor
      · intro hd
        cases hd with
        | mem hn => exact .mem fun hl => hn ((hlive x).mpr (Or.inl hl))
      · intro hd
        cases hd with
        | mem hn => exact .mem fun hl => ((hlive x).mp hl).elim hn hx
  have hγΘ : BC.LftDead Θ γ := (hdeadIff γ fun f hf => (hfs f hf).2.2.2.2.2.1).mpr hγdead
  have hcross : BC.ExtSubtypeMode.cross Θ (.sharedExists ρ) γ =
      BC.ExtSubtypeMode.cross Γ.toLftCtx (.sharedExists ρ) γ := by
    have hρ := hdeadIff ρ fun f hf => (hfs f hf).2.2.2.2.2.2
    have h1 : BC.LftLe Θ ρ γ ↔ BC.LftLe Γ.toLftCtx ρ γ :=
      ⟨fun h => .deadLe (hρ.mp (Pin.dead_of_le_dead h hγΘ)),
        fun h => .deadLe (hρ.mpr (Pin.dead_of_le_dead h hγdead))⟩
    simp only [BC.ExtSubtypeMode.cross]
    by_cases hA1 : BC.LftLe Γ.toLftCtx ρ γ
    · rw [if_pos hA1, if_pos (h1.mpr hA1)]
    · rw [if_neg hA1, if_neg (fun h => hA1 (h1.mp h)), if_pos (.deadLe hγΘ),
        if_pos (.deadLe hγdead)]
  have hfirst : BC.ExtSubtype D Δ.toBC (.ext Θ) ∅ (.sharedExists ρ)
      (.mutBorrow none τ_p_0 τ_c_0) (.mutBorrow γ τ_p τ_c_0) :=
    BC.ExtSubtype.mutBorrowExists (α := none) (β := γ) (τ_p := τ_p_0)
      (τ_c := τ_c_0) rfl rfl rfl (.deadLe hγΘ)
      ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩ hcompat
      (BC.ExtSubtype.refl_ext _)
  have key : ∀ c, Relation.ReflTransGen (Pin.Step D Δ (.ext Γ) (Pin.aliasCtx (.ext Γ) fs κs) ∅
      (BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ)) τ_c_0 c →
      c.WellFormed D Δ.toBC ∧ Relation.ReflTransGen (Pin.StepM D Δ (.ext Γ)
        (Pin.aliasCtx (.ext Γ) fs κs) ∅ (PinB.StepMode U (.ext Γ) (.sharedExists ρ)))
        (.mutBorrow γ τ_p τ_c_0) (.mutBorrow γ τ_p c) := by
    intro c hcc
    induction hcc with
    | refl => exact ⟨hw, .refl⟩
    | tail _ hbc ih =>
      obtain ⟨X, m₁, hm₁, hbc⟩ := hbc
      rw [Pin.ext_ctx, ← hΘ] at hbc
      rcases hm₁ with rfl | ⟨r, μ, hr, rfl, hrμ⟩
      case inl =>
        rw [← hcross] at hbc
        exact ⟨hbc.wf_fwd hD ih.1, ih.2.trans (rawExists_toStepM hΘ (Or.inl rfl)
          (mutBorrowExists_lift_raw hD hγΘ ih.1 hbc))⟩
      case inr =>
        -- a pinned step in a longer mode `shared-exists(μ)` (`r ≤ μ`, where
        -- `shared-exists(r) = cross(shared-exists(ρ), γ)`): `r` is dead (`γ` is, and `r` is
        -- `γ` or below it), so the step is lowered to `shared-exists(r)`
        -- (`ExtSubtype.lower_dead`) and lifted as in the case above
        have hrΘ : BC.ExtSubtypeMode.cross Θ (.sharedExists ρ) γ = .sharedExists r := by
          rw [hcross]
          exact hr
        have hrdead : BC.LftDead Θ r := by
          have hr' := hrΘ
          simp only [BC.ExtSubtypeMode.cross] at hr'
          split_ifs at hr' with h₁ h₂
          · cases hr'
            exact Pin.dead_of_le_dead h₁ hγΘ
          · cases hr'
            exact hγΘ
        by_cases hrX : BC.ExtLftCtx.NotForbidden ⟨Θ, X, ∅⟩ r
        case pos =>
          have hlow := hbc.lower_dead (Or.inr ⟨μ, rfl⟩) hrdead hrX
          rw [← hrΘ] at hlow
          exact ⟨hlow.wf_fwd hD ih.1, ih.2.trans (rawExists_toStepM hΘ (Or.inl rfl)
            (mutBorrowExists_lift_raw hD hγΘ ih.1 hlow))⟩
        case neg =>
          -- the step binds the dead crossing lifetime `r = g`: rebound to bind a fresh
          -- lifetime first (`ExtSubtype.lower_dead_rebind`), the endpoints reconnected by steps
          -- binding nothing
          obtain ⟨g, rfl⟩ : ∃ g, r = some g := by
            rcases r with _ | g
            · exact absurd (fun _ hx => by cases hx) hrX
            · exact ⟨g, rfl⟩
          have hgdead : g ∉ Θ.live := by
            cases hrdead with
            | mem hn => exact hn
          obtain ⟨a', b', Y, s₁, s₂, s₃, hwa', hwb'⟩ :=
            ExtSubtype.lower_dead_rebind hD (Or.inr ⟨μ, rfl⟩) hgdead ih.1 hbc
          rw [← hrΘ] at s₁ s₂ s₃
          exact ⟨hbc.wf_fwd hD ih.1,
            ((ih.2.trans (rawExists_toStepM hΘ (Or.inl rfl)
              (mutBorrowExists_lift_raw hD hγΘ ih.1 s₁))).trans
              (rawExists_toStepM hΘ (Or.inl rfl) (mutBorrowExists_lift_raw hD hγΘ hwa' s₂))).trans
              (rawExists_toStepM hΘ (Or.inl rfl) (mutBorrowExists_lift_raw hD hγΘ hwb' s₃))⟩
  refine ⟨fs, κs, ⟨hA.1, hA.2.1, fun f hf => ?_, hA.2.2.2⟩,
    Relation.ReflTransGen.head ⟨∅, _, Or.inl rfl, by rw [Pin.ext_ctx, ← hΘ]; exact hfirst⟩
      (key τ_c hc).2⟩
  obtain ⟨hΓf, hc0, hcf, hp0, hp, hγf, -⟩ := hfs f hf
  simp only [BC.ExtLftCtx.lifetimes_ext, BC.Value.allLifetimes, Finset.mem_union, not_or]
  refine ⟨⟨hΓf, ⟨?_, hp0⟩, hc0⟩, ⟨?_, hp⟩, hcf⟩
  · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  · rcases γ with _ | g
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
    · simp only [ne_eq, Option.some.injEq] at hγf
      simp only [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at ⊢
      simpa [eq_comm] using hγf


/-- `Chain.mutBorrowExists_liftB` as an unbounded pinned relation. -/
theorem Chain.mutBorrowExists_lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ρ γ : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    (hD : D.WellFormed) (hw : τ_c_0.WellFormed D Δ.toBC)
    (hcompat : BC.Compat D τ_p_0 τ_p) (hγdead : BC.LftDead Γ γ)
    (h : Pin D Δ (.ext Γ) ∅
      (BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ) τ_c_0 τ_c) :
    Pin D Δ (.ext Γ) ∅ (.sharedExists ρ)
      (.mutBorrow none τ_p_0 τ_c_0) (.mutBorrow γ τ_p τ_c) :=
  (Chain.mutBorrowExists_liftB (U := []) hD hw hcompat hγdead h).toPin

/-- A shared view of a transparent wrapper is a shared view of its child. -/
theorem SharedSubtypeVT.coreChild_skip
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {allow : Bool}
    {m : BC.ExtSubtypeMode} {v c : Value} {τ : BC.Value} (hm : m.IsShared)
    (hD : D.WellFormed) (hc : v.coreChild = some c)
    (hw : v.WellFormed D Δ Γ Α allow) (hs : SharedSubtypeVT D Δ Γ m v τ) :
    SharedSubtypeVT D Δ Γ m c τ := by
  /- TODO(exadt-w3): the proof composes the child's view of its shared core
     (`Value.sharedCore_shared`) with the bound `core(v) ≤ τ` (`toSharedCore`) by
     `SharedSubtypeVT.trans`; the bound is now pinned (`⟨Γ, X, ∅⟩`, binding the hidden
     lifetimes of folded ADT values), while `trans` composes with extended subtyping in
     `ext(Γ)`. Needs `SharedSubtypeVT.trans` for a pinned step (`X ⊆ Γ.live ∖ Γ.frozen`). -/
  sorry

/-- A shared view of a ghost holder `GH(v₀, η⃗)` is a shared view of its content: the only
    rule leaving a ghost holder is SharedSubtype-Ghost, the `-Right` rules and
    SharedSubtype-Bottom being transparent in the value. -/
theorem SharedSubtypeVT.ghost_inv
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ m v τ) :
    ∀ {v₀ : Value} {ηs : List Lifetime}, v = .ghost v₀ ηs → SharedSubtypeVT D Δ Γ m v₀ τ := by
  induction h with
  | ghost hv hs ih =>
      intro v₀ ηs he
      rw [hv] at he
      cases he
      exact hs
  | resBorrowRight ht hs ih =>
      intro v₀ ηs he
      exact .resBorrowRight ht (ih he)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro v₀ ηs he
      exact .resLoanDeadRight ht hd hpc hcf (ih he)
  | bot ht hc =>
      intro v₀ ηs he
      subst he
      exact .bot ht (by simpa only [CompatType, Value.toBC] using hc)
  | mutLoanRight ht hs ih =>
      intro v₀ ηs he
      exact .mutLoanRight ht (ih he)
  | shrLoanRight ht hs ih =>
      intro v₀ ηs he
      exact .shrLoanRight ht (ih he)
  | existsSubsume hm hs hb ih =>
      intro v₀ ηs he
      exact .existsSubsume hm (ih he) hb
  | lower hm hle hs ih =>
      intro v₀ ηs he
      exact .lower hm hle (ih he)
  | ifThenElseTrue hv | ifThenElseFalse hv
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv
  | resBorrowExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv
  | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv
  | activatedResLoanSkip hv | box hv | tuple hv | fnPtr hv | botBot hv | botEnter hv
  | shrLoanLeft hv | adt hv | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv =>
      intro v₀ ηs he
      rw [hv] at he
      cases he

/-- `SharedSubtypeVT.ghost_inv` for a bounded view. -/
theorem SharedSubtypeVTB.ghost_inv
    {U : List (Option Lifetime)} {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value} (h : SharedSubtypeVTB D Δ U Γ m v τ) :
    ∀ {v₀ : Value} {ηs : List Lifetime}, v = .ghost v₀ ηs → SharedSubtypeVTB D Δ U Γ m v₀ τ := by
  induction h with
  | ghost hv hs ih =>
      intro v₀ ηs he
      rw [hv] at he
      cases he
      exact hs
  | resBorrowRight ht hs ih =>
      intro v₀ ηs he
      exact .resBorrowRight ht (ih he)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro v₀ ηs he
      exact .resLoanDeadRight ht hd hpc hcf (ih he)
  | bot ht hc =>
      intro v₀ ηs he
      subst he
      exact .bot ht (by simpa only [CompatType, Value.toBC] using hc)
  | mutLoanRight ht hs ih =>
      intro v₀ ηs he
      exact .mutLoanRight ht (ih he)
  | shrLoanRight ht hs ih =>
      intro v₀ ηs he
      exact .shrLoanRight ht (ih he)
  | existsSubsume hm hs hb ih =>
      intro v₀ ηs he
      exact .existsSubsume hm (ih he) hb
  | lower hm hle hU hs ih =>
      intro v₀ ηs he
      exact .lower hm hle hU (ih he)
  | ifThenElseTrue hv | ifThenElseFalse hv
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv
  | resBorrowExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv
  | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv
  | activatedResLoanSkip hv | box hv | tuple hv | fnPtr hv | botBot hv | botEnter hv
  | shrLoanLeft hv | adt hv | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv =>
      intro v₀ ηs he
      rw [hv] at he
      cases he

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.ToBC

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
        (.mutLoanDeadLeft rfl (by simp only [Value.sharedCore]) hm.ne_fnptr .empty
          (BC.ExtSubtype.refl_ext _))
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

/-- A pinned chain on the current views of a mutable borrow climbing from the dead
    lifetime `∅` to a dead crossing lifetime `γ^?` (ExtSubtype-MutableBorrow-Exists at each
    step, the first one also changing the promise to a compatible one). -/
theorem Chain.mutBorrowExists_lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ρ γ : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    (hcompat : BC.Compat D τ_p_0 τ_p) (hγdead : BC.LftDead Γ γ)
    (h : Pin D Δ (.ext Γ) ∅
      (BC.ExtSubtypeMode.cross Γ (.sharedExists ρ) γ) τ_c_0 τ_c) :
    Pin D Δ (.ext Γ) ∅ (.sharedExists ρ)
      (.mutBorrow none τ_p_0 τ_c_0) (.mutBorrow γ τ_p τ_c) := by
  have hnf : ∀ X : Finset Lifetime, BC.ExtLftCtx.NotForbidden ⟨Γ.toLftCtx, X, ∅⟩ γ := by
    intro X
    -- TODO(exadt-w3): a step of a pinned relation may bind any set `X`, in particular the
    -- dead crossing lifetime `γ^?`, and ExtSubtype-MutableBorrow-Exists then needs `γ^? ∉ X`. Needs:
    -- the lifetimes a step binds can be renamed away from `γ^?` (a bound lifetime is
    -- replaceable by a fresh one), or a pinned chain whose steps avoid `γ^?`.
    sorry
  refine Pin.cons (BC.ExtSubtype.mutBorrowExists (α := none) (β := γ) (τ_p := τ_p_0)
      (τ_c := τ_c_0) rfl rfl rfl (.deadLe hγdead)
      ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩ hcompat
      (BC.ExtSubtype.refl_ext _)) ?_
  exact h.mapGen_ext (fun c => .mutBorrow γ τ_p c)
    (fun X a b hab => BC.ExtSubtype.mutBorrowExists rfl rfl rfl (BC.LftLe.refl rfl)
      ⟨hnf X, hnf X⟩ (BC.Compat.refl rfl) (by rw [BC.LftSet.filterLe_empty]; exact hab))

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
  | mutLoanRightExists ht hm hs hb ih =>
      intro v₀ ηs he
      exact .mutLoanRightExists ht hm (ih he) hb
  | resBorrowRightExists ht hm hs hb ih =>
      intro v₀ ηs he
      exact .resBorrowRightExists ht hm (ih he) hb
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

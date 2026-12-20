module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.AnchorFree

/-!
# Pieces of the snapshot inversion (R0″ item 2)

The snapshot chain bounds a crossed promise's region `x` at `M`'s image by a region `y` of the
enclosing fold's field type. Two of its three steps are here:

* **`BC.SubtypeTF.mutBorrow_snapshot`** (step 2): a trans-free derivation from a mutable borrow
  `&α mut (p | c)` (the crossed `E`) reaches, through the target's loan wrappers, either a mutable
  borrow `&β mut (p' | c')` with `β ≤ α` and `p' ≤ p` (the snapshot promise below `E`'s promise),
  or a `⊥` (the "⊥ above" case).
* **`BC.TypeDecl.mem_fieldTypes_lifetimes`**: a lifetime of an instantiated field type is a
  header argument, an existential, or a lifetime of a type argument, so a snapshot region `y` read
  in a fold's field type is BC-visible in the fold's header or one of its existentials
  (`Env.FoldSnapRegion`).

Steps 1 and 3 (the path inversions down the loan spine to `E`, and inside the promises down to
`M`'s image) are not here. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **Step 2 of the snapshot chain**: from a mutable borrow, a trans-free derivation reaches a
    mutable borrow below the source's region with a promise below the source's, or a `⊥`, through
    the target's loan wrappers, in a context below `Θ₀` (kills allowed). -/
theorem SubtypeTF.mutBorrow_snapshot {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ : LftCtx}
    {α : Option Lifetime} {p c : Ty} : ∀ (m : Nat) (Γ : LftCtx) (Α : LftSet) (t : Ty),
      sizeOf t < m → CtxBelow Θ₀ Γ → SubtypeTF D Δ Γ Α (.mutBorrow α p c) t →
      ∃ (Γ' : LftCtx) (i : Ty), CtxBelow Θ₀ Γ' ∧ Ty.LoanWrap t i ∧
        ((∃ (β : Option Lifetime) (p' c' : Ty), i = .mutBorrow β p' c' ∧ LftLe Γ' β α ∧
            SubtypeTF D Δ Γ' ∅ p' p) ∨ (∃ τ_b, i = .bot τ_b) ∨
          (∃ (β : Option Lifetime) (p' c' : Ty), i = .mutBorrow β p' c' ∧ LftDead Γ' β) ∨
          ∃ (β : Option Lifetime) (τ' : Ty), i = .shrBorrow β τ' ∧ LftDead Γ' β) := by
  intro m
  induction m with
  | zero => intro _ _ _ hlt; omega
  | succ m ih =>
    intro Γ Α t hlt hΓ h
    cases h with
    | refl he =>
        subst he
        exact ⟨Γ, _, hΓ, .self, .inl ⟨α, p, c, rfl, .reflOld rfl, .refl rfl⟩⟩
    | mutBorrow h0 h1 hge hp hc hwp =>
        simp only [Ty.mutBorrow.injEq] at h0
        obtain ⟨e0, rfl, rfl⟩ := h0
        have e0' := congrArg LftVar.toFree? e0
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
        subst e0' h1
        exact ⟨Γ, _, hΓ, .self, .inl ⟨_, _, _, rfl, hge, hp⟩⟩
    | mutLoanRightForget h0 h1 hsub hf =>
        subst h1
        obtain ⟨Γ', i, hΓ', hw, hi⟩ := ih _ Α _
          (by simp only [Ty.mutLoan.sizeOf_spec] at hlt; omega) (hΓ.kill _) (h0 ▸ hsub)
        exact ⟨Γ', i, hΓ', .mutLoan hw, hi⟩
    | mutLoanRight h0 h1 hsub =>
        subst h1
        obtain ⟨Γ', i, hΓ', hw, hi⟩ := ih _ Α _
          (by simp only [Ty.mutLoan.sizeOf_spec] at hlt; omega) hΓ (h0 ▸ hsub)
        exact ⟨Γ', i, hΓ', .mutLoan hw, hi⟩
    | shrLoanRight h0 h1 hsub =>
        subst h1
        obtain ⟨Γ', i, hΓ', hw, hi⟩ := ih _ _ _
          (by simp only [Ty.shrLoan.sizeOf_spec] at hlt; omega) hΓ (h0 ▸ hsub)
        exact ⟨Γ', i, hΓ', .shrLoan hw, hi⟩
    | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
        rename_i α' _ _ _ _
        subst h1
        obtain ⟨Γ', i, hΓ', hw, hi⟩ := ih _ Α _
          (by
            simp only [Ty.resLoan.sizeOf_spec, Ty.mutLoan.sizeOf_spec] at hlt ⊢
            have := sizeOf_optLftVar_pos (α' : Option LftVar)
            omega) hΓ hsub
        exact ⟨Γ', i, hΓ', .resLoan hw, hi⟩
    | resBorrowRight h1 hsub hw₁ =>
        rename_i α' _ _ _
        subst h1
        obtain ⟨Γ', i, hΓ', hw, hi⟩ := ih _ Α _
          (by
            simp only [Ty.resBorrow.sizeOf_spec, Ty.mutBorrow.sizeOf_spec] at hlt ⊢
            have := sizeOf_optLftVar_pos (α' : Option LftVar)
            omega) hΓ hsub
        exact ⟨Γ', i, hΓ', .resBorrow hw, hi⟩
    | bot h0 h1 hf hc hw =>
        subst h1
        exact ⟨Γ, _, hΓ, .self, .inr (.inl ⟨_, rfl⟩)⟩
    | mutBorrowDeadRight h1 hd =>
        subst h1
        exact ⟨Γ, _, hΓ, .self, .inr (.inr (.inl ⟨_, _, _, rfl, hd⟩))⟩
    | shrBorrowDeadRight h1 hd =>
        subst h1
        exact ⟨Γ, _, hΓ, .self, .inr (.inr (.inr ⟨_, _, rfl, hd⟩))⟩
    | _ => simp only [reduceCtorEq] at *

/-- **A lifetime of an instantiated field type** is a header argument, an existential, or a
    lifetime of a type argument. -/
theorem TypeDecl.mem_fieldTypes_lifetimes {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {γs : List (Option Lifetime)} {k : Nat}
    {τf : Ty} (hk : (T_d.fieldTypesExists n αs τs γs)[k]? = some τf) {y : Lifetime}
    (hy : y ∈ τf.lifetimes) : some y ∈ αs ∨ some y ∈ γs ∨ ∃ v ∈ τs, y ∈ v.lifetimes := by
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map] at hk
  obtain ⟨τ₀, -, rfl⟩ := Option.map_eq_some_iff.mp hk
  rcases Ty.mem_substDecl_lifetimes τ₀ hy with hα | hv
  · simp only [List.mem_map, List.mem_append] at hα
    obtain ⟨o, ho, he⟩ := hα
    have ho' : o = some y := by
      cases o with
      | none => simp [LftVar.ofOpt] at he
      | some z => simpa [LftVar.ofOpt] using he
    subst ho'
    rcases ho with ho | ho
    · obtain ⟨i, -, hi⟩ := List.mem_mapIdx.mp ho
      left
      cases hai : αs[i]? with
      | none => simp [hai] at hi
      | some o => simpa [hai, ← hi] using List.mem_of_getElem? hai
    · exact .inr (.inl ho)
  · exact .inr (.inr hv)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- **A field-type region is a fold-pass snapshot region** when the fold's BC-visible lifetimes
    (its header and type arguments) are outside `γs ∪ hidden` (`Env.not_foldHidden_of_outer` /
    `_of_valid` for a fold seen by BC) and its existentials satisfy the conditions of
    `Env.existentialRegion_not_bad` (`Env.unanchored_no_anchor`, `Env.existential_not_chain`). -/
theorem Env.foldSnapRegion_of_fieldType {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}
    {α₀ : Lifetime} {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} {ηs : List Lifetime} {k : Nat} {τf : BC.Ty}
    (hK : ∀ y ∈ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes,
      ¬ Env.FoldHiddenUp Γ γs Ω y)
    (hex : ∀ η ∈ ηs, η ∈ Ω.hidden ∧ (∀ z, (z, η) ∉ Ω.anchors) ∧ η ≠ α₀ ∧ η ∉ Ω.chain α₀)
    (hk : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τf) {y : Lifetime}
    (hy : y ∈ τf.lifetimes) : Env.FoldSnapRegion Γ γs Ω α₀ (some y) := by
  intro y' hy'
  cases hy'
  rcases BC.TypeDecl.mem_fieldTypes_lifetimes hk hy with hα | hγ | ⟨v, hv, hyv⟩
  · refine .inl (hK y ?_)
    simp only [BC.Ty.lifetimes]
    refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ?_))
    exact ⟨BC.LftVar.ofOpt (some y), List.mem_map_of_mem hα, by
      simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]⟩
  · obtain ⟨η, hη, he⟩ := List.mem_map.mp hγ
    cases he
    exact .inr (hex y hη)
  · refine .inl (hK y ?_)
    simp only [BC.Ty.lifetimes]
    exact Finset.mem_union_right _ (BC.List.mem_foldl_union_lifetimes hv _ hyv)

/-- **Item 3: a target shared-loan region on the image is not bad** at the fold pass when it is
    itself a fold-pass snapshot region (`∅`, outside `γs ∪ hidden`, or an unanchored existential
    not in `α₀`'s chain): `Env.foldPass_not_normBad_of_snapshot` at `x ≤ x`. -/
theorem Env.foldPass_shrRegion_not_bad {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}
    (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hup : Env.UpWf (hideBase Γ γs) Ω) (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {α₀ a : Lifetime}
    (hα₀_up : ∀ c ∈ Ω.upConstraints,
      ¬ BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some c.longer) (some α₀))
    (hα₀ : Env.FoldHidden γs Ω α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀)) {β : Option Lifetime}
    (hβ : Env.FoldSnapRegion Γ γs Ω α₀ β) : ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a β := by
  cases β with
  | none => exact BC.NormBad.not_none
  | some x =>
      exact Env.foldPass_not_normBad_of_snapshot hh hhw hup hγ_up hα₀_up hα₀ hnp haα (.reflOld rfl)
        hβ

end BorrowCheck.LLBCA

end

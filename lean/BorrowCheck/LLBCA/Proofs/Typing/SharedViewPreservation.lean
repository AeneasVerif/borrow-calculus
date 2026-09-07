/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation — LLBCα subtyping
  preserves the shared views of a well-formed value.

  `SharedSubtypeVT.subtype` and `SharedSubtypeVT.subtype_of_le` transport a
  shared view along a `Subtype` step, via the structural core
  `SharedSubtypeVT.subtype_structural` and the stored-view chain
  `SharedSubtypeVT.chain_from_stored_view`.

  Transport of plain well-formedness along the same `Subtype` step is a separate
  statement that needs none of the shared-subtyping theory; it lives in
  `Typing/WellFormedSubtype.lean`, which this module imports and re-exports.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)


private theorem sizeOf_lt_rightWrapper {v out : Value}
    (h :
      (∃ τ, out = .bot (some v) τ) ∨
      (∃ α₀ α τ_f τs, out = .virtualMutLoan α₀ α v τ_f τs) ∨
      (∃ α, out = .fakeMutLoan α v) ∨
      (∃ vis ℓ α, out = .shrLoan vis ℓ α v)) :
    sizeOf v < sizeOf out := by
  rcases h with ⟨τ, rfl⟩ | ⟨α₀, α, τ_f, τs, rfl⟩ |
      ⟨α, rfl⟩ | ⟨vis, ℓ, α, rfl⟩
  · simp_wf
    omega
  · simp_wf
    omega
  · simp_wf
    omega
  · simp_wf
    omega

theorem SharedSubtypeVT.chain_from_stored_view {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Γwf : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {views : List BC.Value}
    {vl : List Value} {v₀ v_f : Value}
    {τ_view τ : BC.Value}
    (hlen : vl.length = views.length + 1)
    (hfirst : vl[0] = v₀)
    (hlast : vl[views.length] = v_f)
    (hsubs : ∀ i, (hi : i < views.length) →
      Subtype D Δ Γ Α (accumulatedLoanSet Λ vl i)
        (vl.get ⟨i, by rw [hlen]; omega⟩)
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩))
    (htos : ∀ i, (hi : i < views.length) →
      ToBC
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩)
        (views.get ⟨i, hi⟩))
    (hsteps : ∀ {ad : Bool} (i : Nat), (hi : i < views.length) →
      Value.WellFormed D Δ Γwf Α
        (vl.get ⟨i, by rw [hlen]; omega⟩) ad →
      SharedSubtypeVT D Δ Γ'
        (vl.get ⟨i, by rw [hlen]; omega⟩) τ →
      SharedSubtypeVT D Δ Γ'
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩) τ)
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hwf₀ : v₀.WellFormed D Δ Γwf Α allowDead)
    (hmem : τ_view ∈ views)
    (hanchor : ∀ {w : Value} {ad : Bool}, w.WellFormed D Δ Γwf Α ad →
      ToBC w τ_view → SharedSubtypeVT D Δ Γ' w τ) :
    SharedSubtypeVT D Δ Γ' v_f τ := by
  have hwfs : ∀ i, (hi : i ≤ views.length) →
      Value.WellFormed D Δ Γwf Α
        (vl.get ⟨i, by rw [hlen]; omega⟩) true := by
    intro i hi
    induction i with
    | zero =>
        simpa [hfirst] using hwf₀.to_allowDead
    | succ i ih =>
        exact Value.WellFormed.subtype_of_le hD hΓwf
          (ih (Nat.le_of_succ_le hi))
          (hsubs i (Nat.lt_of_succ_le hi))
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  have hto := htos j hj
  have hviewEq : views[j] = τ_view := hget
  have htoView : ToBC
      (vl.get ⟨j + 1, by rw [hlen]; omega⟩) τ_view := by
    simpa only [List.get_eq_getElem, hviewEq] using hto
  have hanchor : SharedSubtypeVT D Δ Γ'
      (vl.get ⟨j + 1, by rw [hlen]; omega⟩) τ :=
    hanchor (hwfs (j + 1) (by omega)) htoView
  have hafter : ∀ k, (hjk : j + 1 ≤ k) →
      (hk : k ≤ views.length) →
      SharedSubtypeVT D Δ Γ'
        (vl.get ⟨k, by rw [hlen]; omega⟩) τ := by
    intro k hjk hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases heq : k + 1 = j + 1
        · simpa [heq] using hanchor
        · exact hsteps k (by omega)
            (hwfs k (by omega))
            (ih (by omega) (by omega))
  have hfinal := hafter views.length (by omega) (Nat.le_refl _)
  simpa only [List.get_eq_getElem, hlast] using hfinal
/-- `CompatType.subtype` specialised to the shape used throughout the
    structural lemma below: the target's well-formedness and the source's
    deep constructor-indexing are both derivable from the source's. -/
private theorem CompatType.subtype_of_le {Δ : TyVarCtx} {Γ Γwf : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΓwf : BC.Ctx.Le Γ Γwf)
    {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hsub : Subtype D Δ Γ Α Λ v v')
    (hwf : v.WellFormed D Δ Γwf Α true) :
    CompatType D v' τ :=
  hcompat.subtype hD hsub hwf
    (Value.WellFormed.subtype_of_le hD hΓwf hwf hsub)
    (Value.WellFormed.consIndexedDeep _ hwf)

private theorem SharedSubtypeVT.subtype_structural {Δ : TyVarCtx} {Γ Γ' Γwf : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : v.WellFormed D Δ Γwf Α true)
    (hshared : SharedSubtypeVT D Δ Γ' v τ)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    SharedSubtypeVT D Δ Γ' v' τ := by
  have key : ∀ {Γ Γwf : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value},
      BC.Ctx.Le Γ Γwf →
      Subtype D Δ Γ Α Λ v v' →
      ∀ fuel (Γ' : LftCtx) (τ : BC.Value),
      sizeOf τ < fuel →
      BC.Ctx.Le Γ Γ' →
      BC.Ctx.Le Γwf Γ' →
      v.WellFormed D Δ Γwf Α true →
      SharedSubtypeVT D Δ Γ' v τ →
      SharedSubtypeVT D Δ Γ' v' τ := by
    /- The recursion is lexicographic on (the `Subtype` derivation, `sizeOf τ`):
       the `Subtype-Adt` field step descends a sub-derivation while moving to a
       *computed* field type of unbounded size, whereas the
       `SharedSubtype-MutableLoan-Right` / `SharedSubtype-SharedLoan-Right` peels
       keep the derivation and shrink the target. `Subtype.rec` therefore runs
       outermost, and each of its cases opens its own `fuel` induction on
       `sizeOf τ`. An outer fuel on `sizeOf v` would not do: `Subtype-Trans`
       recurses at an intermediate value of unbounded size. -/
    intro Γ Γwf Α Λ v v' hΓwf hsub
    apply Subtype.rec (t := hsub)
      (motive_1 := fun Α _ v v' _ =>
        ∀ fuel (Γ' : LftCtx) (τ : BC.Value), sizeOf τ < fuel →
          BC.Ctx.Le Γ Γ' →
          BC.Ctx.Le Γwf Γ' →
          v.WellFormed D Δ Γwf Α true →
          SharedSubtypeVT D Δ Γ' v τ → SharedSubtypeVT D Δ Γ' v' τ)
      (motive_2 := fun _ _ _ _ => True)
    case refl =>
      intro Α Λ v v' hv fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v'
      exact hshared
    case transRule =>
      intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      have hshared₁ :=
        ih₀₁ fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      have hwf₁ :=
        Value.WellFormed.subtype_of_le hD hΓwf hwf h₀₁
      exact ih₁₂ fuel Γ' τ hsize hΓΓ' hWfΓ' hwf₁ hshared₁
    case mutBorrow =>
      intro Α Λ v v' ℓ α₀ α β τ_p τ'_p v_c v'_c
        hv hv' hα hpromise hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      cases hshared with
      | var hv hτ hcontains => cases hv
      | mutBorrow hsource hτ hge hcompat hinner =>
          injection hsource
          subst_vars
          refine .mutBorrow rfl rfl hge
            (BC.Compat.trans
              (hpromise.toCompat hD
                ((BC.Subtype.wellFormed_compat hD hpromise).1.mpr
                  hwf.2.2.2))
              hcompat)
            ?_
          exact ih (fuel + 1) Γ' _ (by
            simp only [BC.Value.mutBorrow.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf.2.2.1 hinner
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              (.mutBorrow rfl rfl hα hpromise hsubInner) hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf
              (.mutBorrow rfl rfl hα hpromise hsubInner) hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf
              (.mutBorrow rfl rfl hα hpromise hsubInner) hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case deadMutBorrow =>
      intro Α Λ v v' α β τ_p τ'_p τ_c τ'_c v_inner hv hv' hα
        hpromise hcurrent fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.deadMutBorrow α τ_p τ_c v_inner)
          (.deadMutBorrow β τ'_p τ'_c v_inner) :=
        .deadMutBorrow rfl rfl hα hpromise hcurrent
      have hsourceDead : BC.LftDead Γ' α := by
        cases v_inner with
        | none => exact hWfΓ'.lftDead hwf.2.1
        | some v_inner => exact hWfΓ'.lftDead hwf.2.1
      cases hshared with
      | var hv hτ hcontains => cases hv
      | deadMutBorrow hsource hτ hge hcompat hinner =>
          injection hsource
          subst_vars
          exact .mutBorrowDeadRight rfl
            (BC.LftDead.leDead hsourceDead hge)
            ((SharedSubtypeVT.toCompat hD hwf
              (.deadMutBorrow rfl rfl hge hcompat
                hinner)).subtype_of_le hD hΓwf hsubSelf hwf)
      | deadMutBorrowSkip hsource hinner =>
          cases v_inner with
          | none => simp at hsource
          | some v_inner =>
              injection hsource with _ _ _ hopt
              injection hopt with hinnerEq
              subst hinnerEq
              exact .deadMutBorrowSkip rfl hinner
      | bot hτ hcompat => exact .bot hτ (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case shrBorrow =>
      intro Α Λ v v' ℓ P α₀ τ₀ α β τ_b τ'_b hv hv' hα hstored
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      cases hshared with
      | var hv hτ hcontains => cases hv
      | shrBorrow hsource hτ hge hview =>
          injection hsource
          subst_vars
          exact .shrBorrow rfl rfl hge hview
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored) hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf
              (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored) hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf
              (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored) hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case deadShrBorrow =>
      intro Α Λ v v' α β τ_b τ'_b v_inner hv hv' hα hstored
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.deadShrBorrow α τ_b v_inner)
          (.deadShrBorrow β τ'_b v_inner) :=
        .deadShrBorrow rfl rfl hα hstored
      have hdeadSource : BC.LftDead Γ' α :=
        match v_inner with
        | none => hWfΓ'.lftDead hwf.1
        | some _ => hWfΓ'.lftDead hwf.1
      cases hshared with
      | var hv hτ hcontains => cases hv
      | deadShrBorrow hsource hτ hge hview =>
          injection hsource
          subst_vars
          exact .shrBorrowDeadRight rfl
            (BC.LftDead.leDead hdeadSource hge)
            ((SharedSubtypeVT.toCompat hD hwf
              (.deadShrBorrow rfl rfl hge
                hview)).subtype_of_le hD hΓwf hsubSelf hwf)
      | deadShrBorrowSkip hsource hinner =>
          cases v_inner with
          | none => simp at hsource
          | some v_inner =>
              injection hsource with _ _ hopt
              injection hopt with hinnerEq
              subst hinnerEq
              exact .deadShrBorrowSkip rfl hinner
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case mutLoan =>
      intro Α Λ v v' vis vis' ℓ α₀ α β τ_f τs τs' hv hv' hα hprefix
        hseq hdead fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.mutLoan vis ℓ α₀ α τ_f τs)
          (.mutLoan vis' ℓ α₀ β τ_f τs') :=
        .mutLoan rfl rfl hα hprefix hseq hdead
      cases hshared with
      | var hv hτ hcontains => cases hv
      | mutLoan hsource hge hmem hview =>
          injection hsource
          subst_vars
          obtain ⟨suffix, rfl⟩ := hprefix
          exact .mutLoan rfl hge
            (by
              simp only [List.mem_cons, List.mem_append] at hmem ⊢
              rcases hmem with hmem | hmem
              · exact Or.inl hmem
              · exact Or.inr (Or.inl hmem))
            hview
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case cyclicMutLoan =>
      intro Α Λ v v' vis vis' ℓ α β τ_f τs τs' hv hv' hα hprefix
        hseq hdead fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.cyclicMutLoan vis ℓ α τ_f τs)
          (.cyclicMutLoan vis' ℓ β τ_f τs') :=
        .cyclicMutLoan rfl rfl hα hprefix hseq hdead
      cases hshared with
      | var hv hτ hcontains => cases hv
      | cyclicMutLoan hsource hmem hview =>
          /- `SharedSubtype-CyclicMutableLoan` puts no constraint on the view's
             lifetime: a cyclic loan's *initial* lifetime — the analogue of an
             `ML`'s `α₀` — is the lifetime of a borrow that has already ended,
             hence dead, hence below every `β`. With no such premise the view
             set does not depend on the current `α`, so raising it by
             `Subtype-CyclicMutableLoan` preserves every view and the branch is
             a verbatim transposition of the concrete `Subtype-MutableLoan`
             one. -/
          injection hsource
          subst_vars
          obtain ⟨suffix, rfl⟩ := hprefix
          exact .cyclicMutLoan rfl
            (by
              simp only [List.mem_cons, List.mem_append] at hmem ⊢
              rcases hmem with hmem | hmem
              · exact Or.inl hmem
              · exact Or.inr (Or.inl hmem))
            hview
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case cyclicMutBorrow =>
      intro Α Λ v v' ℓ α β τ_p τ_c τ'_p τ'_c v_c hv hv'
        hα hpromise hcurrent fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.cyclicMutBorrow ℓ α τ_p τ_c v_c)
          (.cyclicMutBorrow ℓ β τ'_p τ'_c v_c) :=
        .cyclicMutBorrow rfl rfl hα hpromise hcurrent
      cases hshared with
      | var hv hτ hcontains => cases hv
      | cyclicMutBorrow hsource hτ hαB hpromiseS hsharedC =>
          /- A cyclic mutable borrow is a dead borrow, so the BC view is a
             *dead* mutable borrow and `SharedSubtype-MutableBorrow-Dead-Right`
             applies to the retyped value — exactly as in the
             `Subtype-DeadMutableBorrow` case above. Deadness of the view's
             lifetime now comes from the source value's own dead lifetime
             (`Value.WellFormed`) pushed down along `SharedSubtype`'s
             `LftGe`. -/
          injection hsource
          subst_vars
          exact .mutBorrowDeadRight rfl
            (BC.LftDead.leDead (hWfΓ'.lftDead hwf.2.1) hαB)
            ((SharedSubtypeVT.toCompat hD hwf
              (.cyclicMutBorrow rfl rfl hαB hpromiseS
                hsharedC)).subtype_of_le hD hΓwf hsubSelf hwf)
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
    case virtualMutLoan =>
      intro Α Λ v v' v_inner v'_inner α₀ α β τ_f τ_v τs τs'
        hv hv' hα hprefix hsubInner hseq hto hbase hforget ih _
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      cases hshared with
      | var hv hτ hcontains => cases hv
      | virtualMutLoan hsource hge hmem hview =>
          injection hsource
          subst_vars
          obtain ⟨suffix, rfl⟩ := hprefix
          exact .virtualMutLoan rfl hge
            (by
              simp only [List.mem_cons, List.mem_append] at hmem ⊢
              rcases hmem with hmem | hmem
              · exact Or.inl hmem
              · exact Or.inr (Or.inl hmem))
            hview
      | virtualMutLoanSkip hsource hinner =>
          injection hsource
          subst_vars
          exact .virtualMutLoanSkip rfl
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' hwf.1 hinner)
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                hto hbase hforget) hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf
              (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                hto hbase hforget) hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf
              (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                hto hbase hforget) hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case fakeMutLoan =>
      intro Α Λ v v' v_inner v'_inner α β hv hv' hα hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      cases hshared with
      | var hv hτ hcontains => cases hv
      | fakeMutLoan hsource hτ hge hinner =>
          injection hsource
          subst_vars
          exact .mutLoanRight rfl (.fakeMutLoanSkip rfl
            (ih (fuel + 1) (Γ'.kill _) _ (by
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf
              (hinner.mono (BC.Ctx.Le.kill_self Γ' _))))
      | fakeMutLoanSkip hsource hinner =>
          injection hsource
          subst_vars
          exact .fakeMutLoanSkip rfl
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' hwf hinner)
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf (.fakeMutLoan rfl rfl hα hsubInner) hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf (.fakeMutLoan rfl rfl hα hsubInner) hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf (.fakeMutLoan rfl rfl hα hsubInner) hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case virtualMutLoanDeadLeft =>
      intro Α Λ v v' v_inner α₀ α τ_f τs vl
        hv hdead hlen hfirst hlast hsubs htos ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.virtualMutLoan α₀ α v_inner τ_f τs) v' :=
        .virtualMutLoanDeadLeft vl rfl hdead
          hlen hfirst hlast hsubs htos
      have hwfs : ∀ i, (hi : i ≤ (τ_f :: τs).length) →
          Value.WellFormed D Δ Γwf Α
            (vl.get ⟨i, by rw [hlen]; omega⟩) true := by
        intro i hi
        induction i with
        | zero =>
            simpa [hfirst] using hwf.1
        | succ i ihIndex =>
            exact Value.WellFormed.subtype_of_le hD hΓwf
              (ihIndex (Nat.le_of_succ_le hi))
              (hsubs i (Nat.lt_of_succ_le hi))
      cases hshared with
      | var hv hτ hcontains => cases hv
      | virtualMutLoan hsource hge hmem hview =>
          injection hsource with heqα₀ heqα heqv heqτ heqτs
          cases heqα₀
          cases heqα
          cases heqv
          cases heqτ
          cases heqτs
          have hsharedMid := SharedSubtypeVT.chain_from_stored_view hD
            hlen hfirst hlast hsubs htos
            (fun i hi _ hsharedi =>
              ih i hi (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ'
                (hwfs i (Nat.le_of_lt hi)) hsharedi)
            hΓwf hwf.1 hmem
            (fun hwfa htoa => by
              have hexact := hwfa.shared_toBC hD
              rw [htoa.toBC_eq] at hexact
              exact SharedSubtypeVT.trans hD hwfa
                (.mutLoanRight rfl
                  (hexact.mono (BC.Ctx.Le.trans hWfΓ'
                    (BC.Ctx.Le.kill_self Γ' _))))
                hview)
          exact hsharedMid
      | virtualMutLoanSkip hsource hinner =>
          injection hsource with heqα₀ heqα heqv heqτ heqτs
          cases heqv
          have hsharedChain : ∀ i, (hi : i ≤ (τ_f :: τs).length) →
              SharedSubtypeVT D Δ Γ'
                (vl.get ⟨i, by rw [hlen]; omega⟩) τ := by
            intro i hi
            induction i with
            | zero =>
                simpa [hfirst] using hinner
            | succ i ihIndex =>
                exact ih i (Nat.lt_of_succ_le hi)
                  (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ'
                  (hwfs i (Nat.le_of_succ_le hi))
                  (ihIndex (Nat.le_of_succ_le hi))
          have hfinal :=
            hsharedChain (τ_f :: τs).length (Nat.le_refl _)
          simpa only [List.get_eq_getElem, hlast] using hfinal
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf hsubSelf hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case fakeMutLoanDeadLeft =>
      intro Α Λ v v' v_inner α hv hdead hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      cases hshared with
      | var hv hτ hcontains => cases hv
      | fakeMutLoan hsource hτ hge hinner =>
          injection hsource
          subst_vars
          exact .mutLoanRight rfl
            (ih (fuel + 1) (Γ'.kill _) _ (by
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf
              (hinner.mono (BC.Ctx.Le.kill_self Γ' _)))
      | fakeMutLoanSkip hsource hinner =>
          injection hsource
          subst_vars
          exact ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' hwf hinner
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              (.fakeMutLoanDeadLeft rfl hdead hsubInner) hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdeadTarget hcompat =>
          exact .mutBorrowDeadRight hτ hdeadTarget
            (hcompat.subtype_of_le hD hΓwf
              (.fakeMutLoanDeadLeft rfl hdead hsubInner) hwf)
      | shrBorrowDeadRight hτ hdeadTarget hcompat =>
          exact .shrBorrowDeadRight hτ hdeadTarget
            (hcompat.subtype_of_le hD hΓwf
              (.fakeMutLoanDeadLeft rfl hdead hsubInner) hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case shrLoan =>
      intro Α Λ v v' v_inner v'_inner vis vis' ℓ α β hv hv' hα hguard
        hsubInner ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      /- The payload's well-formedness index is the *source*'s
         (`if vis then insert α Α else Α`), while the sub-derivation runs at the
         *target*'s (`if vis' then insert β Α else Α`). Moving between the two
         is exactly what `Subtype-SharedLoan`'s side condition pays for: at
         `vis' = true` the target's `β` dominates `α` (`hα`), and at
         `vis' = false` `hguard` justifies dropping `α` outright. -/
      have hwfInner :
          v_inner.WellFormed D Δ Γwf (if vis' = true then insert β Α else Α)
            true := by
        obtain ⟨-, hwfSrc⟩ := hwf
        cases vis with
        | true =>
            cases vis' with
            | true =>
                refine hwfSrc.relax_alpha (fun γ hγ => ?_)
                rcases Finset.mem_insert.mp hγ with rfl | hγ
                · exact ⟨β, Finset.mem_insert_self _ _, hΓwf.lftLe hα⟩
                · exact ⟨γ, Finset.mem_insert_of_mem hγ, BC.LftLe.refl rfl⟩
            | false =>
                refine hwfSrc.change_alpha (fun γ hγ => ?_)
                rcases Finset.mem_insert.mp hγ with rfl | hγ
                · rcases hguard rfl with hdead | ⟨γ₀, hγ₀, hle₀⟩
                  · /- `α ≤ β` with `β` dead makes `α` dead, and a dead lifetime
                       is below *every* lifetime (`Lft-Dead-Le`). So whenever
                       `Α` is nonempty this closes at the default mode; only
                       `Α = ∅` needs `allowDead`. -/
                    have hdeadα := hΓwf.lftDead (hdead.leDead hα)
                    rcases Finset.eq_empty_or_nonempty Α with rfl | ⟨δ, hδ⟩
                    · exact Or.inl hdeadα
                    · exact Or.inr ⟨δ, hδ, BC.LftLe.deadLe hdeadα⟩
                  · exact Or.inr ⟨γ₀, hγ₀, hΓwf.lftLe (BC.LftLe.trans hα hle₀)⟩
                · exact Or.inr ⟨γ, hγ, BC.LftLe.refl rfl⟩
        | false =>
            cases vis' with
            | true => exact hwfSrc.mono_alpha (Finset.subset_insert _ _)
            | false => exact hwfSrc
      cases hshared with
      | var hv hτ hcontains => cases hv
      | shrLoan hsource hτ hinner =>
          injection hsource
          subst_vars
          exact .shrLoan rfl rfl
            (ih (fuel + 1) Γ' _ (by
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ' hwfInner hinner)
      | shrLoanLeft hsource hinner =>
          injection hsource
          subst_vars
          exact .shrLoanLeft rfl
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' hwfInner hinner)
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              (.shrLoan rfl rfl hα hguard hsubInner) hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf
              (.shrLoan rfl rfl hα hguard hsubInner) hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf
              (.shrLoan rfl rfl hα hguard hsubInner) hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case shrLoanDeadLeft =>
      intro Α Λ v v' v_inner vis ℓ α hv hdead hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      /- Dropping a shared loan of a dead lifetime moves the payload from
         `insert α Α` back to `Α`; the loan's own deadness is what justifies
         every hidden loan below that was justified by `α`. -/
      have hwfInner : v_inner.WellFormed D Δ Γwf Α true := by
        obtain ⟨-, hwfSrc⟩ := hwf
        cases vis with
        | false => exact hwfSrc
        | true =>
            refine hwfSrc.change_alpha (fun γ hγ => ?_)
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · /- The dropped loan's lifetime is dead, hence below every
                 lifetime (`Lft-Dead-Le`): nonempty `Α` closes this at the
                 default mode, `Α = ∅` is the only case needing `allowDead`. -/
              have hdeadα := hΓwf.lftDead hdead
              rcases Finset.eq_empty_or_nonempty Α with rfl | ⟨δ, hδ⟩
              · exact Or.inl hdeadα
              · exact Or.inr ⟨δ, hδ, BC.LftLe.deadLe hdeadα⟩
            · exact Or.inr ⟨γ, hγ, BC.LftLe.refl rfl⟩
      cases hshared with
      | var hv hτ hcontains => cases hv
      | shrLoan hsource hτ hinner =>
          injection hsource
          subst_vars
          exact .shrLoanRight rfl
            (ih (fuel + 1) Γ' _ (by
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ' hwfInner hinner)
      | shrLoanLeft hsource hinner =>
          injection hsource
          subst_vars
          exact ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' hwfInner hinner
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              (.shrLoanDeadLeft rfl hdead hsubInner) hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdeadTarget hcompat =>
          exact .mutBorrowDeadRight hτ hdeadTarget
            (hcompat.subtype_of_le hD hΓwf
              (.shrLoanDeadLeft rfl hdead hsubInner) hwf)
      | shrBorrowDeadRight hτ hdeadTarget hcompat =>
          exact .shrBorrowDeadRight hτ hdeadTarget
            (hcompat.subtype_of_le hD hΓwf
              (.shrLoanDeadLeft rfl hdead hsubInner) hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case box =>
      intro Α Λ v v' v_inner v'_inner hv hv' hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      cases hshared with
      | var hv hτ hcontains => cases hv
      | box hsource hτ hinner =>
          injection hsource
          subst_vars
          refine .box rfl rfl ?_
          exact ih (fuel + 1) Γ' _ (by
            simp only [BC.Value.box.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf (.box rfl rfl hsubInner) hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf (.box rfl rfl hsubInner) hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf (.box rfl rfl hsubInner) hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case tuple =>
      intro Α Λ v v' vs vs' hv hv' hlen hsubs
        ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      have hsubTuple : Subtype D Δ Γ Α Λ (.tuple vs) (.tuple vs') :=
        .tuple rfl rfl hlen hsubs
      cases hshared with
      | var hv hτ hcontains => cases hv
      | tuple hsource hτ hlenShared hshareds =>
          injection hsource
          subst_vars
          rename_i sourceVs τs
          refine .tuple rfl rfl (hlen.symm.trans hlenShared)
            (fun i hi => ?_)
          have hiSource : i < sourceVs.length := by omega
          exact ih i hiSource (fuel + 1) Γ' _ (by
            have hcomponent :=
              BC.Value.getElem_size_lt τs i (by omega)
            omega) hΓΓ'
              hWfΓ'
              (Values.WellFormed.get hwf i hiSource)
              (hshareds i hiSource)
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf hsubTuple hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf hsubTuple hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf hsubTuple hwf)
      | lit hv _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case bot =>
      intro Α Λ v v' v_inner v'_inner τ_b hv hv' hsubInner
        hforget hcompat ih _ fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      exact .botEnter rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hshared)
    case botBotEmpty =>
      intro Α Λ v v' τ₀ τ₁ hv hv' hcompat
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.bot none τ₀) (.bot none τ₁) :=
        .botBotEmpty rfl rfl hcompat
      cases hshared with
      | var hv hτ hcontains => cases hv
      | botBot hsource hτ hview =>
          injection hsource
          subst_vars
          exact .botBot rfl rfl
            (BC.Compat.trans (BC.Compat.symm hcompat) hview)
      | bot hτ hview =>
          exact .bot hτ (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hview =>
          exact .mutBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdead hview =>
          exact .shrBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | botEnter hsource _ => simp at hsource
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case botBotValue =>
      intro Α Λ v v' v_inner w_inner τ₀ τ₁ hv hv' hcompat
        hsubInner hforget hinnerCompat ih _
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.bot (some v_inner) τ₀) (.bot (some w_inner) τ₁) :=
        .botBotValue rfl rfl hcompat hsubInner hforget hinnerCompat
      cases hshared with
      | var hv hτ hcontains => cases hv
      | botBot hsource hτ hview =>
          injection hsource
          subst_vars
          exact .botBot rfl rfl
            (BC.Compat.trans (BC.Compat.symm hcompat) hview)
      | botEnter hsource hinner =>
          injection hsource with heqv heqτ
          injection heqv
          subst_vars
          exact .botEnter rfl
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' hwf.2.2.1 hinner)
      | bot hτ hview =>
          exact .bot hτ (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hview =>
          exact .mutBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdead hview =>
          exact .shrBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case mutBorrowDeadRight =>
      intro Α Λ v v' α τ_p τ_c hv' hdead
        hforget hpc hcompat _
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      exact .deadMutBorrowSkip hv'
        hshared
    case shrBorrowDeadRight =>
      intro Α Λ v v' α τ_b hv' hdead
        hforget hcompat _
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      exact .deadShrBorrowSkip hv'
        hshared
    case virtualMutLoanRight =>
      intro Α Λ v v' v_inner v'_inner α τ_f τ_v τs hv hv'
        hlive hsubInner hforget hto hbase hseq ih _
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      exact .virtualMutLoanSkip rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hshared)
    case fakeMutLoanRight =>
      intro Α Λ v v' v_inner v'_inner α hv hv' hsubInner ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      exact .fakeMutLoanSkip rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hshared)
    case shrLoanRight =>
      intro Α Λ v v' v_inner v'_inner vis ℓ α hv hv' hfresh
        _hvalueFresh hguard hsubInner ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      have hwfInner :
          v_inner.WellFormed D Δ Γwf (if vis = true then insert α Α else Α)
            true := by
        cases vis with
        | true => exact hwf.mono_alpha (Finset.subset_insert _ _)
        | false => exact hwf
      exact .shrLoanLeft rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwfInner hshared)
    case adt =>
      intro Α Λ v v' T n? cons cons' αs αs' τs τs' vs vs'
        hv hv' hbcsub hlen hfieldsub hfieldTypes hconsSome ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hshared
      subst v
      subst v'
      have hsubAdt :
          Subtype D Δ Γ Α Λ
            (.adt T n? cons αs τs vs)
            (.adt T n? cons' αs' τs' vs') :=
        .adt rfl rfl hbcsub hlen hfieldsub hfieldTypes hconsSome
      cases hshared with
      | var hv hτ hcontains => cases hv
      | adt hsource hτ hd hcompat hidx hm hftEq hlenf hfields =>
          injection hsource with _ hn?eq hconseq hαseq hτseq hvseq
          subst_vars
          /- `Subtype-Adt` moves the value's ADT arguments from `ᾱ τ̄` to
             `ᾱ' τ̄'`, and `SharedSubtype-Adt`'s header is stated at the value's
             arguments. Because the header is a *compatibility* — symmetric
             and transitive — the span completes: `Subtype-Adt`'s BC premise is
             a compatibility between the two argument tuples, so composing its
             inverse with the stored header gives the header at `ᾱ' τ̄'`. -/
          have hcompat' :=
            (BC.Subtype.toCompat hD hbcsub hwf.2.2).symm.trans hcompat
          refine .adt rfl rfl hd hcompat' rfl hm rfl (by omega) (fun k hk hk' => ?_)
          /- The field premise is transported by the `Subtype-Adt` field
             sub-derivation `ih k`, at the *computed* field type
             `(fieldTypes m ᾱ'✝ τ̄'✝)[k]`. This is the recursion that forces the
             lexicographic order: the target is unbounded, so `ih` is used at a
             fresh fuel of its own, which is available precisely because
             `Subtype.rec` runs outside the `fuel` induction. -/
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ'
            (Values.WellFormed.get hwf.2.1 k hkv)
            (hfields k hkv hk')
      | cons hsource hτ hbccompat hlenμ hfieldsv =>
          injection hsource
          subst_vars
          rename_i sourceVs μs
          refine .cons rfl rfl ?_ (hlen.symm.trans hlenμ)
            (fun k hk => ?_)
          · /- Exactly as in the `SharedSubtype-Adt` case above: `Subtype-Adt`
               moves the value's ADT arguments from `ᾱ τ̄` to `ᾱ' τ̄'`, while
               `SharedSubtype-Cons`'s header is stated at `ᾱ τ̄`. Both this
               header and `Subtype-Adt`'s BC premise are compatibilities,
               and compatibility is symmetric and transitive, so the span
               `ᾱ' τ̄' ← ᾱ τ̄ → ᾱ'✝ τ̄'✝` completes. An ordering header does not
               complete it -- witness: a covariant `struct S⟨'a⟩ { f : &'a u32 }` with two
               incomparable lifetimes below a common bound. -/
            exact (BC.Subtype.toCompat hD hbcsub hwf.2.2).symm.trans hbccompat
          · have hkSource : k < sourceVs.length := by omega
            exact ih k hkSource (fuel + 1) Γ' _ (by
              have hcomponent :=
                BC.Values.getElem_sizeOf_lt μs k (by omega)
              simp only [BC.Value.cons.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ'
              (Values.WellFormed.get hwf.2.1 k hkSource)
              (hfieldsv k hkSource)
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hsubAdt hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf hsubAdt hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf hsubAdt hwf)
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrowSkip hv _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | deadShrBorrowSkip hv _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
    case lit => intros; trivial
    case var => intros; trivial
    case tuple => intros; trivial
    case mutBorrow => intros; trivial
    case deadMutBorrow => intros; trivial
    case mutLoan => intros; trivial
    case cyclicMutLoan => intros; trivial
    case cyclicMutBorrow => intros; trivial
    case virtualMutLoan => intros; trivial
    case fakeMutLoan => intros; trivial
    case shrLoan => intros; trivial
    case shrBorrow => intros; trivial
    case deadShrBorrow => intros; trivial
    case box => intros; trivial
    case bot => intros; trivial
    case adt => intros; trivial
  exact key hΓwf hsub (sizeOf τ + 1) Γ' τ (by omega) hΓΓ' hWfΓ' hwf hshared

/-- Ordinary LLBCα subtyping preserves every shared view of a well-formed value.

This is one of the the key theorems to prove that ending a (virtual) mutable loan is sound:
when doing so we have to make sure the shared views over the mutable loan are preserved.
The idea (and it is actually used in the proof of the theorem itself) is that when ending
the (virtual) mutable loan, we can update the hidden/given back value through subtyping
by making it go through the chain of future views stored in the loan. As subtyping preserves
shared views, we know that the final value we derive will respect all the intermediate shared
views we saved in the snapshot. -/
theorem SharedSubtypeVT.subtype {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hshared : SharedSubtypeVT D Δ Γ v τ)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    SharedSubtypeVT D Δ Γ v' τ :=
  SharedSubtypeVT.subtype_structural hD
    (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ)
    hwf.to_allowDead hshared hsub

theorem SharedSubtypeVT.subtype_of_le {Δ : TyVarCtx} {Γ Γ' Γwf : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : v.WellFormed D Δ Γwf Α allowDead)
    (hshared : SharedSubtypeVT D Δ Γ' v τ)
    (hsub : Subtype D Δ Γ Α Λ v v') :
    SharedSubtypeVT D Δ Γ' v' τ :=
  SharedSubtypeVT.subtype_structural hD
    hΓΓ' hΓwf hWfΓ' hwf.to_allowDead hshared hsub
end BorrowCheck.LLBCA

end

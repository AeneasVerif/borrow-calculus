/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation — LLBCα subtyping
  shared-view preservation obligations for well-formed values.

  `SharedSubtypeVT.subtype` and `SharedSubtypeVT.subtype_of_le` transport a
  shared view along a `Subtype` step, via the structural core
  `SharedSubtypeVT.subtype_structural` and the stored-view chain
  `SharedSubtypeVT.chain_from_stored_view`.
  The structural core remains admitted at conditional elimination, which loses
  a retained conditional shared view. The stored-view chain is conditional.

  Transport of plain well-formedness along the same `Subtype` step is a separate
  statement that needs none of the shared-subtyping theory; it lives in
  `Typing/WellFormedSubtype.lean`, which this module imports and re-exports.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.GuardsKnown
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeResolved
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem resLoanRight_rank {τ p c f : BC.Value} {α β : Option Lifetime}
    (ht : τ = .resLoan α p c β f) :
    sizeOf (BC.Value.mutLoan β f) < sizeOf τ := by
  subst ht
  cases α with
  | none => simp; omega
  | some α => simp; omega

theorem resBorrowRight_rank {τ p f : BC.Value} {α β : Option Lifetime}
    (ht : τ = .resBorrow α p β f) :
    sizeOf (BC.Value.mutBorrow β f p) < sizeOf τ := by
  subst ht
  cases α with
  | none => simp; omega
  | some α => simp; omega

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
    {Γ Γ' Γwf : LftCtx} {S : SymbolFacts}
    {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {views : List BC.Value}
    {vl : List Value} {v₀ v_f : Value}
    {τ_view τ : BC.Value}
    (hlen : vl.length = views.length + 1)
    (hfirst : vl[0] = v₀)
    (hlast : vl[views.length] = v_f)
    (hsubs : ∀ i, (hi : i < views.length) →
      Subtype D Δ Γ Α (accumulatedLoanSet Λ vl i) S
        (vl.get ⟨i, by rw [hlen]; omega⟩)
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩))
    (htos : ∀ i, (hi : i < views.length) →
      (vl.get ⟨i + 1, by rw [hlen]; omega⟩).toBC =
        views.get ⟨i, hi⟩)
    (hsteps : ∀ {ad : Bool} (i : Nat), (hi : i < views.length) →
      Value.WellFormed D Δ Γwf S Α
        (vl.get ⟨i, by rw [hlen]; omega⟩) ad →
      Value.GuardsKnown S (vl.get ⟨i, by rw [hlen]; omega⟩) →
      SharedSubtypeVT D Δ Γ' S
        (vl.get ⟨i, by rw [hlen]; omega⟩) τ →
      SharedSubtypeVT D Δ Γ' S
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩) τ)
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hwf₀ : v₀.WellFormed D Δ Γwf S Α allowDead)
    (hguard₀ : Value.GuardsKnown S v₀)
    (hmem : τ_view ∈ views)
    (hanchor : ∀ {w : Value} {ad : Bool}, w.WellFormed D Δ Γwf S Α ad →
      Value.GuardsKnown S w →
      w.toBC = τ_view → SharedSubtypeVT D Δ Γ' S w τ) :
    SharedSubtypeVT D Δ Γ' S v_f τ := by
  have hgs : ∀ i, (hi : i ≤ views.length) →
      Value.GuardsKnown S (vl.get ⟨i, by rw [hlen]; omega⟩) := by
    intro i hi
    induction i with
    | zero =>
        simp only [List.get_eq_getElem, hfirst]
        exact @hguard₀
    | succ i ih =>
        exact Subtype.guardsKnown (hsubs i (Nat.lt_of_succ_le hi))
          (ih (Nat.le_of_succ_le hi))
  have hwfs : ∀ i, (hi : i ≤ views.length) →
      Value.WellFormed D Δ Γwf S Α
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
  have htoView :
      (vl.get ⟨j + 1, by rw [hlen]; omega⟩).toBC = τ_view := by
    simpa only [List.get_eq_getElem, hviewEq] using hto
  have hanchor : SharedSubtypeVT D Δ Γ' S
      (vl.get ⟨j + 1, by rw [hlen]; omega⟩) τ :=
    hanchor (hwfs (j + 1) (by omega)) (hgs (j + 1) (by omega)) htoView
  have hafter : ∀ k, (hjk : j + 1 ≤ k) →
      (hk : k ≤ views.length) →
      SharedSubtypeVT D Δ Γ' S
        (vl.get ⟨k, by rw [hlen]; omega⟩) τ := by
    intro k hjk hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases heq : k + 1 = j + 1
        · simpa [heq] using hanchor
        · exact hsteps k (by omega)
            (hwfs k (by omega)) (hgs k (by omega))
            (ih (by omega) (by omega))
  have hfinal := hafter views.length (by omega) (Nat.le_refl _)
  simpa only [List.get_eq_getElem, hlast] using hfinal
/-- `CompatType.subtype` specialised to the shape used throughout the
    structural lemma below: the target's well-formedness and the source's
    deep constructor-indexing are both derivable from the source's. -/
private theorem CompatType.subtype_of_le {Δ : TyVarCtx} {Γ Γwf : LftCtx} {S : SymbolFacts}
    {Α : BC.LftSet} {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΓwf : BC.Ctx.Le Γ Γwf)
    {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hsub : Subtype D Δ Γ Α Λ S v v')
    (hwf : v.WellFormed D Δ Γwf S Α true) :
    CompatType D v' τ :=
  hcompat.subtype hD hsub hwf
    (Value.WellFormed.subtype_of_le hD hΓwf hwf hsub)

private theorem activatedLoan_payload_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {ad : Bool} {α β : Option Lifetime}
    {p c f : BC.Value} {v : Value}
    (hw : (Value.activatedResLoan α p c β f v).WellFormed D Δ Γ S Α ad) :
    BC.Compat D v.toBC (Value.activatedResLoan α p c β f v).toBC := by
  have hr := hw.2.1
  simp only [BC.Value.WellFormed] at hr
  apply BC.Compat.ofShape hw.2.2.1.toBC hw.toBC
  have he := hw.2.2.2.toShape
  simp only [BC.Value.shape] at he
  simpa only [Value.toBC, BC.Value.shape] using
    he.trans (hr.1.symm.trans hr.2.1).toShape.symm

private theorem activatedBorrow_payload_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {ad : Bool} {α β : Option Lifetime}
    {p f : BC.Value} {v : Value}
    (hw : (Value.activatedResBorrow α p β f v).WellFormed D Δ Γ S Α ad) :
    BC.Compat D v.toBC (Value.activatedResBorrow α p β f v).toBC := by
  apply BC.Compat.ofShape hw.2.1.toBC hw.toBC
  simpa only [Value.toBC, BC.Value.shape] using hw.2.2.toShape

/- The loan payload eliminator uses generic reserved-right directly. The
   borrow eliminator remains conditional at live reservation lifetimes. -/
private theorem SharedSubtypeVT.activatedLoan_payload_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {S : SymbolFacts} {source : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ S source τ) :
    ∀ {α β : Option Lifetime} {p c f : BC.Value} {v : Value}
      {Γwf : LftCtx} {Α : BC.LftSet} {ad : Bool},
      source = .activatedResLoan α p c β f v →
      source.WellFormed D Δ Γwf S Α ad → SharedSubtypeVT D Δ Γ S v τ := by
  induction h with
  | activatedResLoan hv ht hd hp hc ho hi ih =>
      intro α β p c f v Γwf Α ad he hw
      subst hv
      cases he
      subst ht
      simp only [BC.Value.WellFormed] at ho
      exact .resLoanDeadRight rfl hd ho.1 (ho.1.symm.trans ho.2.1) hi
  | activatedResLoanSkip hv hi ih =>
      intro α β p c f v Γwf Α ad he hw
      subst hv
      cases he
      exact hi
  | resLoanDeadRight ht hd hpc hcf hi ih =>
      intro α β p c f v Γwf Α ad he hw
      exact .resLoanDeadRight ht hd hpc hcf (ih he hw)
  | resBorrowDeadRight ht hi ih =>
      intro α β p c f v Γwf Α ad he hw
      exact .resBorrowDeadRight ht (ih he hw)
  | mutLoanRight ht hi ih =>
      intro α β p c f v Γwf Α ad he hw
      exact .mutLoanRight ht (ih he hw)
  | shrLoanRight ht hi ih =>
      intro α β p c f v Γwf Α ad he hw
      exact .shrLoanRight ht (ih he hw)
  | ifThenElseKnownIntroTrue ht hg hi hc hwo ih =>
      intro α β p c f v Γwf Α ad he hw
      exact .ifThenElseKnownIntroTrue ht hg (ih he hw) hc hwo
  | ifThenElseKnownIntroFalse ht hg hi hc hwo ih =>
      intro α β p c f v Γwf Α ad he hw
      exact .ifThenElseKnownIntroFalse ht hg (ih he hw) hc hwo
  | bot ht hc =>
      intro α β p c f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .bot ht ((activatedLoan_payload_compat hw).trans hc)
  | mutBorrowDeadRight ht hd hc =>
      intro α β p c f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .mutBorrowDeadRight ht hd ((activatedLoan_payload_compat hw).trans hc)
  | shrBorrowDeadRight ht hd hc =>
      intro α β p c f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .shrBorrowDeadRight ht hd ((activatedLoan_payload_compat hw).trans hc)
  | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
  | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | box hv | adt hv | cons hv
  | botBot hv | botEnter hv | shrLoanLeft hv | symbolicElim hv | symbolicSubtype hv
  | ifThenElseTrue hv | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv =>
      intro α β p c f v Γwf Α ad he hw
      rw [hv] at he
      cases he

private theorem SharedSubtypeVT.activatedBorrow_payload_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {S : SymbolFacts} {source : Value} {τ : BC.Value}
    (hD : D.WellFormed) (h : SharedSubtypeVT D Δ Γ S source τ) :
    ∀ {α β : Option Lifetime} {p f : BC.Value} {v : Value}
      {Γwf : LftCtx} {Α : BC.LftSet} {ad : Bool},
      source = .activatedResBorrow α p β f v →
      source.WellFormed D Δ Γwf S Α ad → SharedSubtypeVT D Δ Γ S v τ := by
  induction h with
  | activatedResBorrow hv ht hi ih =>
      intro α β p f v Γwf Α ad he hw
      subst hv
      cases he
      subst ht
      apply hi.trans hD hw.2.1
      exact .transRule (.resBorrowDeadRight rfl rfl .empty)
        (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl))
  | activatedResBorrowSkip hv hi ih =>
      intro α β p f v Γwf Α ad he hw
      subst hv
      cases he
      exact hi
  | resLoanDeadRight ht hd hpc hcf hi ih =>
      intro α β p f v Γwf Α ad he hw
      exact .resLoanDeadRight ht hd hpc hcf (ih he hw)
  | resBorrowDeadRight ht hi ih =>
      intro α β p f v Γwf Α ad he hw
      exact .resBorrowDeadRight ht (ih he hw)
  | mutLoanRight ht hi ih =>
      intro α β p f v Γwf Α ad he hw
      exact .mutLoanRight ht (ih he hw)
  | shrLoanRight ht hi ih =>
      intro α β p f v Γwf Α ad he hw
      exact .shrLoanRight ht (ih he hw)
  | ifThenElseKnownIntroTrue ht hg hi hc hwo ih =>
      intro α β p f v Γwf Α ad he hw
      exact .ifThenElseKnownIntroTrue ht hg (ih he hw) hc hwo
  | ifThenElseKnownIntroFalse ht hg hi hc hwo ih =>
      intro α β p f v Γwf Α ad he hw
      exact .ifThenElseKnownIntroFalse ht hg (ih he hw) hc hwo
  | bot ht hc =>
      intro α β p f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .bot ht ((activatedBorrow_payload_compat hw).trans hc)
  | mutBorrowDeadRight ht hd hc =>
      intro α β p f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .mutBorrowDeadRight ht hd ((activatedBorrow_payload_compat hw).trans hc)
  | shrBorrowDeadRight ht hd hc =>
      intro α β p f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .shrBorrowDeadRight ht hd ((activatedBorrow_payload_compat hw).trans hc)
  | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
  | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResLoanSkip hv | box hv | adt hv | cons hv
  | botBot hv | botEnter hv | shrLoanLeft hv | symbolicElim hv | symbolicSubtype hv
  | ifThenElseTrue hv | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv =>
      intro α β p f v Γwf Α ad he hw
      rw [hv] at he
      cases he

theorem Value.GuardsKnown.lit_none {S : SymbolFacts} {l : Literal} :
    Value.GuardsKnown S (.lit none l) :=
  Value.GuardsKnown.leaf (fun h => by cases h) (fun hc => by simp [Value.childAt] at hc)

private theorem SharedSubtypeVT.subtype_structural {Δ : TyVarCtx} {Γ Γ' Γwf : LftCtx} {S : SymbolFacts}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : v.WellFormed D Δ Γwf S Α true)
    (hgk : Value.GuardsKnown S v)
    (hshared : SharedSubtypeVT D Δ Γ' S v τ)
    (hsub : Subtype D Δ Γ Α Λ S v v') :
    SharedSubtypeVT D Δ Γ' S v' τ := by
  /- Physical conditionals are handled through their known guards: the source
  satisfies `Value.GuardsKnown`, so each eliminated or pointwise-retyped
  conditional is re-read through the Known-Elim/Known-Intro rules. -/
  have key : ∀ {Γ Γwf : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value},
      BC.Ctx.Le Γ Γwf →
      Subtype D Δ Γ Α Λ S v v' →
      ∀ fuel (Γ' : LftCtx) (τ : BC.Value),
      sizeOf τ < fuel →
      BC.Ctx.Le Γ Γ' →
      BC.Ctx.Le Γwf Γ' →
      v.WellFormed D Δ Γwf S Α true →
      Value.GuardsKnown S v →
      SharedSubtypeVT D Δ Γ' S v τ →
      SharedSubtypeVT D Δ Γ' S v' τ := by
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
      (motive_1 := fun Α _ S₀ v v' _ =>
        ∀ fuel (Γ' : LftCtx) (τ : BC.Value), sizeOf τ < fuel →
          BC.Ctx.Le Γ Γ' →
          BC.Ctx.Le Γwf Γ' →
          v.WellFormed D Δ Γwf S₀ Α true →
          Value.GuardsKnown S₀ v →
          SharedSubtypeVT D Δ Γ' S₀ v τ → SharedSubtypeVT D Δ Γ' S₀ v' τ)
      (motive_2 := fun _ _ _ _ => True)
    case refl =>
      intro Α Λ S₀ v v' hv fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v'
      exact hshared
    case transRule =>
      intro Α Λ S₀ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      have hshared₁ :=
        ih₀₁ fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      have hwf₁ :=
        Value.WellFormed.subtype_of_le hD hΓwf hwf h₀₁
      exact ih₁₂ fuel Γ' τ hsize hΓΓ' hWfΓ' hwf₁ (h₀₁.guardsKnown hgk) hshared₁
    case mutBorrow =>
      intro Α Λ S₀ v v' ℓ α₀ α β τ_p τ'_p v_c v'_c
        hv hv' hα hpromise hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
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
            omega) hΓΓ' hWfΓ' hwf.2.2.1
              (hgk.child (e := .deref) rfl) hinner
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' α β τ_p τ'_p τ_c τ'_c v_inner hv hv' hα
        hpromise hcurrent fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.deadMutBorrow α τ_p τ_c v_inner)
          (.deadMutBorrow β τ'_p τ'_c v_inner) :=
        .deadMutBorrow rfl rfl hα hpromise hcurrent
      have hsourceDead : BC.LftDead Γ' α := by
        cases v_inner with
        | none => exact hWfΓ'.lftDead hwf.2.1
        | some v_inner => exact hWfΓ'.lftDead hwf.2.1
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | deadMutBorrow hsource hτ hge hcompat hinner hwτ =>
          injection hsource
          subst_vars
          exact .mutBorrowDeadRight rfl
            (BC.LftDead.leDead hsourceDead hge)
            ((SharedSubtypeVT.toCompat hD hwf
              (.deadMutBorrow rfl rfl hge hcompat
                hinner hwτ)).subtype_of_le hD hΓwf hsubSelf hwf)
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' ℓ P α₀ τ₀ α β τ_b τ'_b hv hv' hα hstored
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | shrBorrow hsource hτ hge hview hwτ =>
          injection hsource
          subst_vars
          exact .shrBorrow rfl rfl hge hview hwτ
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' α β τ_b τ'_b v_inner hv hv' hα hstored
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.deadShrBorrow α τ_b v_inner)
          (.deadShrBorrow β τ'_b v_inner) :=
        .deadShrBorrow rfl rfl hα hstored
      have hdeadSource : BC.LftDead Γ' α :=
        match v_inner with
        | none => hWfΓ'.lftDead hwf.1
        | some _ => hWfΓ'.lftDead hwf.1
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | deadShrBorrow hsource hτ hge hview hwτ =>
          injection hsource
          subst_vars
          exact .shrBorrowDeadRight rfl
            (BC.LftDead.leDead hdeadSource hge)
            ((SharedSubtypeVT.toCompat hD hwf
              (.deadShrBorrow rfl rfl hge
                hview hwτ)).subtype_of_le hD hΓwf hsubSelf hwf)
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' vis vis' ℓ α₀ α β τ_f τs τs' hv hv' hα hprefix
        hseq hdead fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.mutLoan vis ℓ α₀ α τ_f τs)
          (.mutLoan vis' ℓ α₀ β τ_f τs') :=
        .mutLoan rfl rfl hα hprefix hseq hdead
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | mutLoan hsource hge hmem hview hwτ =>
          injection hsource
          subst_vars
          obtain ⟨suffix, rfl⟩ := hprefix
          exact .mutLoan rfl hge
            (by
              simp only [List.mem_cons, List.mem_append] at hmem ⊢
              rcases hmem with hmem | hmem
              · exact Or.inl hmem
              · exact Or.inr (Or.inl hmem))
            hview hwτ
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' vis vis' ℓ α β τ_f τs τs' hv hv' hα hprefix
        hseq hdead fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.cyclicMutLoan vis ℓ α τ_f τs)
          (.cyclicMutLoan vis' ℓ β τ_f τs') :=
        .cyclicMutLoan rfl rfl hα hprefix hseq hdead
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | cyclicMutLoan hsource hmem hview hwτ =>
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
            hview hwτ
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' ℓ α β τ_p τ_c τ'_p τ'_c v_c hv hv'
        hα hpromise hcurrent fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.cyclicMutBorrow ℓ α τ_p τ_c v_c)
          (.cyclicMutBorrow ℓ β τ'_p τ'_c v_c) :=
        .cyclicMutBorrow rfl rfl hα hpromise hcurrent
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | cyclicMutBorrow hsource hτ hαB hpromiseS hsharedC hwτ =>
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
                hsharedC hwτ)).subtype_of_le hD hΓwf hsubSelf hwf)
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' v_inner v'_inner α₀ α β τ_f τs τs'
        hv hv' hα hprefix hsubInner hseq hbase hforget ih _
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | virtualMutLoan hsource hge hmem hview hwτ =>
          injection hsource
          subst_vars
          obtain ⟨suffix, rfl⟩ := hprefix
          exact .virtualMutLoan rfl hge
            (by
              simp only [List.mem_cons, List.mem_append] at hmem ⊢
              rcases hmem with hmem | hmem
              · exact Or.inl hmem
              · exact Or.inr (Or.inl hmem))
            hview hwτ
      | virtualMutLoanSkip hsource hinner =>
          injection hsource
          subst_vars
          exact .virtualMutLoanSkip rfl
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' hwf.1
              (hgk.child (e := .loan) rfl) hinner)
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                hbase hforget) hwf)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
      | mutBorrowDeadRight hτ hdead hcompat =>
          exact .mutBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf
              (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                hbase hforget) hwf)
      | shrBorrowDeadRight hτ hdead hcompat =>
          exact .shrBorrowDeadRight hτ hdead
            (hcompat.subtype_of_le hD hΓwf
              (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                hbase hforget) hwf)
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
      intro Α Λ S₀ v v' v_inner v'_inner α β hv hv' hα hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | fakeMutLoan hsource hτ hge hinner =>
          injection hsource
          subst_vars
          exact .mutLoanRight rfl (.fakeMutLoanSkip rfl
            (ih (fuel + 1) (Γ'.kill _) _ (by
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf (hgk.child (e := .loan) rfl)
              (hinner.mono (BC.Ctx.Le.kill_self Γ' _))))
      | fakeMutLoanSkip hsource hinner =>
          injection hsource
          subst_vars
          exact .fakeMutLoanSkip rfl
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' hwf
              (hgk.child (e := .loan) rfl) hinner)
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' v_inner α₀ α τ_f τs vl
        hv hdead hlen hfirst hlast hsubs htos ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.virtualMutLoan α₀ α v_inner τ_f τs) v' :=
        .virtualMutLoanDeadLeft vl rfl hdead
          hlen hfirst hlast hsubs htos
      have hwfs : ∀ i, (hi : i ≤ (τ_f :: τs).length) →
          Value.WellFormed D Δ Γwf S₀ Α
            (vl.get ⟨i, by rw [hlen]; omega⟩) true := by
        intro i hi
        induction i with
        | zero =>
            simpa [hfirst] using hwf.1
        | succ i ihIndex =>
            exact Value.WellFormed.subtype_of_le hD hΓwf
              (ihIndex (Nat.le_of_succ_le hi))
              (hsubs i (Nat.lt_of_succ_le hi))
      have hgks : ∀ i, (hi : i ≤ (τ_f :: τs).length) →
          Value.GuardsKnown S₀ (vl.get ⟨i, by rw [hlen]; omega⟩) := by
        intro i hi
        induction i with
        | zero =>
            simp only [List.get_eq_getElem, hfirst]
            exact hgk.child (e := .loan) rfl
        | succ i ihIndex =>
            exact Subtype.guardsKnown (hsubs i (Nat.lt_of_succ_le hi))
              (ihIndex (Nat.le_of_succ_le hi))
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | virtualMutLoan hsource hge hmem hview hwτ =>
          injection hsource with heqα₀ heqα heqv heqτ heqτs
          cases heqα₀
          cases heqα
          cases heqv
          cases heqτ
          cases heqτs
          have hsharedMid := SharedSubtypeVT.chain_from_stored_view hD
            hlen hfirst hlast hsubs htos
            (fun i hi _ hgi hsharedi =>
              ih i hi (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ'
                (hwfs i (Nat.le_of_lt hi)) hgi hsharedi)
            hΓwf hwf.1 (hgk.child (e := .loan) rfl) hmem
            (fun hwfa hga htoa => by
              have hexact := hwfa.shared_toBC hD
              rw [htoa] at hexact
              exact SharedSubtypeVT.trans_resolved hD hwfa hga
                (.mutLoanRight rfl
                  (hexact.mono (BC.Ctx.Le.trans hWfΓ'
                    (BC.Ctx.Le.kill_self Γ' _))))
                hview hwτ)
          exact hsharedMid
      | virtualMutLoanSkip hsource hinner =>
          injection hsource with heqα₀ heqα heqv heqτ heqτs
          cases heqv
          have hsharedChain : ∀ i, (hi : i ≤ (τ_f :: τs).length) →
              SharedSubtypeVT D Δ Γ' S₀
                (vl.get ⟨i, by rw [hlen]; omega⟩) τ := by
            intro i hi
            induction i with
            | zero =>
                simpa [hfirst] using hinner
            | succ i ihIndex =>
                exact ih i (Nat.lt_of_succ_le hi)
                  (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ'
                  (hwfs i (Nat.le_of_succ_le hi))
                  (hgks i (Nat.le_of_succ_le hi))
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' v_inner α hv hdead hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | fakeMutLoan hsource hτ hge hinner =>
          injection hsource
          subst_vars
          exact .mutLoanRight rfl
            (ih (fuel + 1) (Γ'.kill _) _ (by
              simp only [BC.Value.mutLoan.sizeOf_spec] at hsize
              omega)
              (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              hwf (hgk.child (e := .loan) rfl)
              (hinner.mono (BC.Ctx.Le.kill_self Γ' _)))
      | fakeMutLoanSkip hsource hinner =>
          injection hsource
          subst_vars
          exact ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' hwf
            (hgk.child (e := .loan) rfl) hinner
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' v_inner v'_inner vis vis' ℓ α β hv hv' hα hguard
        hsubInner ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      /- The payload's well-formedness index is the *source*'s
         (`if vis then insert α Α else Α`), while the sub-derivation runs at the
         *target*'s (`if vis' then insert β Α else Α`). Moving between the two
         is exactly what `Subtype-SharedLoan`'s side condition pays for: at
         `vis' = true` the target's `β` dominates `α` (`hα`), and at
         `vis' = false` `hguard` justifies dropping `α` outright. -/
      have hwfInner :
          v_inner.WellFormed D Δ Γwf S₀ (if vis' = true then insert β Α else Α)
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
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | shrLoan hsource hτ hinner =>
          injection hsource
          subst_vars
          exact .shrLoan rfl rfl
            (ih (fuel + 1) Γ' _ (by
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ' hwfInner
              (hgk.child (e := .loan) rfl) hinner)
      | shrLoanLeft hsource hinner =>
          injection hsource
          subst_vars
          exact .shrLoanLeft rfl
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' hwfInner
              (hgk.child (e := .loan) rfl) hinner)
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' v_inner vis ℓ α hv hdead hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      /- Dropping a shared loan of a dead lifetime moves the payload from
         `insert α Α` back to `Α`; the loan's own deadness is what justifies
         every hidden loan below that was justified by `α`. -/
      have hwfInner : v_inner.WellFormed D Δ Γwf S₀ Α true := by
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
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | shrLoan hsource hτ hinner =>
          injection hsource
          subst_vars
          exact .shrLoanRight rfl
            (ih (fuel + 1) Γ' _ (by
              simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ' hwfInner
              (hgk.child (e := .loan) rfl) hinner)
      | shrLoanLeft hsource hinner =>
          injection hsource
          subst_vars
          exact ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' hwfInner
              (hgk.child (e := .loan) rfl) hinner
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' v_inner v'_inner hv hv' hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | box hsource hτ hinner =>
          injection hsource
          subst_vars
          refine .box rfl rfl ?_
          exact ih (fuel + 1) Γ' _ (by
            simp only [BC.Value.box.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf (hgk.child (e := .deref) rfl) hinner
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' vs vs' hv hv' hlen hsubs
        ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hsubTuple : Subtype D Δ Γ Α Λ S₀ (.tuple vs) (.tuple vs') :=
        .tuple rfl rfl hlen hsubs
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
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
              (hgk.child (e := .field i) (List.getElem?_eq_getElem hiSource))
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' v_inner v'_inner τ_b hv hv' hsubInner
        hforget hcompat ih _ fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      exact .botEnter rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared)
    case botBotEmpty =>
      intro Α Λ S₀ v v' τ₀ τ₁ hv hv' hcompat
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.bot none τ₀) (.bot none τ₁) :=
        .botBotEmpty rfl rfl hcompat
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' v_inner w_inner τ₀ τ₁ hv hv' hcompat
        hsubInner hforget hinnerCompat ih _
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.bot (some v_inner) τ₀) (.bot (some w_inner) τ₁) :=
        .botBotValue rfl rfl hcompat hsubInner hforget hinnerCompat
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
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
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' hwf.2.2.1
              (hgk.child (e := .bot) rfl) hinner)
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
      intro Α Λ S₀ v v' α τ_p τ_c hv' hdead
        hforget hpc hcompat _
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      exact .deadMutBorrowSkip hv'
        hshared
    case shrBorrowDeadRight =>
      intro Α Λ S₀ v v' α τ_b hv' hdead
        hforget hcompat _
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      exact .deadShrBorrowSkip hv'
        hshared
    case virtualMutLoanRight =>
      intro Α Λ S₀ v v' v_inner v'_inner α τ_f τs hv hv'
        hlive hsubInner hforget hbase hseq ih _
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      exact .virtualMutLoanSkip rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared)
    case fakeMutLoanRight =>
      intro Α Λ S₀ v v' v_inner v'_inner α hv hv' hsubInner ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      exact .fakeMutLoanSkip rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared)
    case shrLoanRight =>
      intro Α Λ S₀ v v' v_inner v'_inner vis ℓ α hv hv' hfresh
        _hvalueFresh hguard hsubInner ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hwfInner :
          v_inner.WellFormed D Δ Γwf S₀ (if vis = true then insert α Α else Α)
            true := by
        cases vis with
        | true => exact hwf.mono_alpha (Finset.subset_insert _ _)
        | false => exact hwf
      exact .shrLoanLeft rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwfInner hgk hshared)
    case adt =>
      intro Α Λ S₀ v v' T n cons cons' αs αs' τs τs' vs vs'
        hv hv' hshape hshape' hlenτ hcompatτ hbcsub hlen hfieldsub hfieldTypes ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hsubAdt :
          Subtype D Δ Γ Α Λ S₀
            (.adt T n cons αs τs vs)
            (.adt T n cons' αs' τs' vs') :=
        .adt rfl rfl hshape hshape' hlenτ hcompatτ hbcsub hlen hfieldsub hfieldTypes
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
      | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
          cases hv
      | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | adt hsource hτ hd hlenα hlenτV hcompat hm hftEq hlenf hfields =>
          injection hsource with _ hneq hconseq hαseq hτseq hvseq
          subst_vars
          /- Metadata compatibility composes across the two layouts without
             imposing a semantic comparison on folded lifetime headers. -/
          refine .adt rfl rfl hd hlenα (hlenτ.symm.trans hlenτV)
            (fun j hj => (hcompatτ j (by omega)).symm.trans (hcompat j (by omega)))
            hm rfl (by omega) (fun k hk hk' => ?_)
          /- The field premise is transported by the `Subtype-Adt` field
             sub-derivation `ih k`, at the *computed* field type
             `(fieldTypes m ᾱ'✝ τ̄'✝)[k]`. This is the recursion that forces the
             lexicographic order: the target is unbounded, so `ih` is used at a
             fresh fuel of its own, which is available precisely because
             `Subtype.rec` runs outside the `fuel` induction. -/
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ'
            (Values.WellFormed.get hwf.2.1 k hkv)
            (hgk.child (e := .field k) (List.getElem?_eq_getElem hkv))
            (hfields k hkv hk')
      | cons hsource hτ hlenτV hbccompat hlenμ hfieldsv =>
          injection hsource
          subst_vars
          rename_i sourceVs μs
          refine .cons rfl rfl (hlenτ.symm.trans hlenτV) ?_ (hlen.symm.trans hlenμ)
            (fun k hk => ?_)
          · intro j hj
            exact (hcompatτ j (by omega)).symm.trans (hbccompat j (by omega))
          · have hkSource : k < sourceVs.length := by omega
            exact ih k hkSource (fuel + 1) Γ' _ (by
              have hcomponent :=
                BC.Values.getElem_sizeOf_lt μs k (by omega)
              simp only [BC.Value.cons.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ'
              (Values.WellFormed.get hwf.2.1 k hkSource)
              (hgk.child (e := .field k) (List.getElem?_eq_getElem hkSource))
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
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
    case resLoan =>
      intro Α Λ S₀ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
        hv hv' ha hb hp hi hpre hs hd hf ht hvis ih ihf fuel
      subst v; subst v'
      have hstep : Subtype D Δ Γ Α Λ S₀
          (.resLoan res ℓ α₀ α p c vis β₀ β f ts)
          (.resLoan res' ℓ α₀ α' p' c' vis' β₀ β' f ts') :=
        .resLoan rfl rfl ha hb hp hi hpre hs hd hf ht hvis
      induction fuel with
      | zero => intro Γ' τ hsize; omega
      | succ fuel ihFuel =>
          intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
          cases hshared with
          | resLoanDeadRight ht hd hp hf hi =>
              exact .resLoanDeadRight ht hd hp hf
                (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
          | resBorrowDeadRight ht hi =>
              exact .resBorrowDeadRight ht
                (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
          | resLoan hv ha₀ hb₀ hp₀ hcurrent hmem hview hwτ =>
              cases hv
              have hpwf := (hp.wellFormed_iff hD).mpr hwf.2.2.2.2.2.2.2.2.2.1
              have hmem' := List.mem_cons.mpr (show _ = f ∨ _ ∈ ts' from
                (List.mem_cons.mp hmem).imp_right (fun hm => hpre.sublist.subset hm))
              exact .resLoan rfl ha₀ hb₀ ((hp.toCompat hD hpwf).trans hp₀)
                (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ'
                  hwf.2.2.2.1 (hgk.child (e := .loan) rfl) hcurrent) hmem' hview hwτ
          | bot hτ hc => exact .bot hτ (hc.subtype_of_le hD hΓwf hstep hwf)
          | mutBorrowDeadRight hτ hdead hc =>
              exact .mutBorrowDeadRight hτ hdead (hc.subtype_of_le hD hΓwf hstep hwf)
          | shrBorrowDeadRight hτ hdead hc =>
              exact .shrBorrowDeadRight hτ hdead (hc.subtype_of_le hD hΓwf hstep hwf)
          | mutLoanRight hτ hinner =>
              refine .mutLoanRight hτ ?_
              exact ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega)
                (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self _ _))
                (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self _ _)) hwf hgk hinner
          | shrLoanRight hτ hinner =>
              exact .shrLoanRight hτ
                (ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega) hΓΓ' hWfΓ' hwf hgk hinner)
          | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
          | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
              cases hv
          | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
              exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
                rw [hτ] at hsize
                simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
                omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
          | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
              exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
                rw [hτ] at hsize
                simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
                omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
          | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
          | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
          | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
          | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv
          | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
          | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
          | botEnter hv | shrLoanLeft hv | adt hv | cons hv => cases hv
    case resBorrow =>
      intro Α Λ S₀ v v' res res' ℓ α₀ α α' β₀ β β' p f f' ts ts' hv hv' ha hb hpre hs hf hres fuel
      subst v; subst v'
      have hstep : Subtype D Δ Γ Α Λ S₀
          (.resBorrow res ℓ α₀ α p ts β₀ β f) (.resBorrow res' ℓ α₀ α' p ts' β₀ β' f') :=
        .resBorrow rfl rfl ha hb hpre hs hf hres
      induction fuel with
      | zero => intro Γ' τ hsize; omega
      | succ fuel ihFuel =>
          intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
          cases hshared with
          | resLoanDeadRight ht hd hp hf hi =>
              exact .resLoanDeadRight ht hd hp hf
                (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
          | resBorrowDeadRight ht hi =>
              exact .resBorrowDeadRight ht
                (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
          | resBorrow hv ha₀ hb₀ hmem hc hview hwτ =>
              cases hv
              have hfwf := (hf.wellFormed_iff hD).mpr hwf.2.2.2.2.2.2.2.1
              have hmem' := List.mem_cons.mpr (show _ = p ∨ _ ∈ ts' from
                (List.mem_cons.mp hmem).imp_right (fun hm => hpre.sublist.subset hm))
              exact .resBorrow rfl ha₀ hb₀ hmem' ((hf.toCompat hD hfwf).trans hc) hview hwτ
          | bot hτ hc => exact .bot hτ (hc.subtype_of_le hD hΓwf hstep hwf)
          | mutBorrowDeadRight hτ hdead hc =>
              exact .mutBorrowDeadRight hτ hdead (hc.subtype_of_le hD hΓwf hstep hwf)
          | shrBorrowDeadRight hτ hdead hc =>
              exact .shrBorrowDeadRight hτ hdead (hc.subtype_of_le hD hΓwf hstep hwf)
          | mutLoanRight hτ hinner =>
              refine .mutLoanRight hτ ?_
              exact ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega)
                (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self _ _))
                (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self _ _)) hwf hgk hinner
          | shrLoanRight hτ hinner =>
              exact .shrLoanRight hτ
                (ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega) hΓΓ' hWfΓ' hwf hgk hinner)
          | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
          | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
              cases hv
          | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
              exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
                rw [hτ] at hsize
                simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
                omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
          | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
              exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
                rw [hτ] at hsize
                simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
                omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
          | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
          | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
          | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
          | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resLoan hv
          | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
          | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
          | botEnter hv | shrLoanLeft hv | adt hv | cons hv => cases hv
    case cyclicResLoan =>
      intro Α Λ S₀ v v' c vis vis' ℓ β₀ β β' f ts ts' hv hv' hb hpre hs hd fuel
      subst v; subst v'
      have hstep : Subtype D Δ Γ Α Λ S₀
          (.cyclicResLoan vis ℓ β₀ β f ts c) (.cyclicResLoan vis' ℓ β₀ β' f ts' c) :=
        .cyclicResLoan rfl rfl hb hpre hs hd
      induction fuel with
      | zero => intro Γ' τ hsize; omega
      | succ fuel ihFuel =>
          intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
          cases hshared with
          | resLoanDeadRight ht hd hp hf hi =>
              exact .resLoanDeadRight ht hd hp hf
                (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
          | resBorrowDeadRight ht hi =>
              exact .resBorrowDeadRight ht
                (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
          | cyclicResLoan hv hb₀ hmem hview hwτ =>
              cases hv
              have hmem' := List.mem_cons.mpr (show _ = f ∨ _ ∈ ts' from
                (List.mem_cons.mp hmem).imp_right (fun hm => hpre.sublist.subset hm))
              exact .cyclicResLoan rfl hb₀ hmem' hview hwτ
          | bot hτ hc => exact .bot hτ (hc.subtype_of_le hD hΓwf hstep hwf)
          | mutBorrowDeadRight hτ hdead hc =>
              exact .mutBorrowDeadRight hτ hdead (hc.subtype_of_le hD hΓwf hstep hwf)
          | shrBorrowDeadRight hτ hdead hc =>
              exact .shrBorrowDeadRight hτ hdead (hc.subtype_of_le hD hΓwf hstep hwf)
          | mutLoanRight hτ hinner =>
              refine .mutLoanRight hτ ?_
              exact ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega)
                (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self _ _))
                (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self _ _)) hwf hgk hinner
          | shrLoanRight hτ hinner =>
              exact .shrLoanRight hτ
                (ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega) hΓΓ' hWfΓ' hwf hgk hinner)
          | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
          | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
              cases hv
          | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
              exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
                rw [hτ] at hsize
                simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
                omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
          | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
              exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
                rw [hτ] at hsize
                simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
                omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
          | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
          | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
          | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
          | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resLoan hv | resBorrow hv
          | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
          | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
          | botEnter hv | shrLoanLeft hv | adt hv | cons hv => cases hv
    case cyclicResBorrow =>
      intro Α Λ S₀ v v' ℓ β₀ β β' f f' p ts ts' hv hv' hb hpre hf hs fuel
      subst v; subst v'
      have hstep : Subtype D Δ Γ Α Λ S₀
          (.cyclicResBorrow ℓ β₀ β f p ts) (.cyclicResBorrow ℓ β₀ β' f' p ts') :=
        .cyclicResBorrow rfl rfl hb hpre hf hs
      induction fuel with
      | zero => intro Γ' τ hsize; omega
      | succ fuel ihFuel =>
          intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
          cases hshared with
          | resLoanDeadRight ht hd hp hf hi =>
              exact .resLoanDeadRight ht hd hp hf
                (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
          | resBorrowDeadRight ht hi =>
              exact .resBorrowDeadRight ht
                (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
          | cyclicResBorrow hv hτ hb₀ hmem hc hview hwτ =>
              cases hv
              have hfwf := (hf.wellFormed_iff hD).mpr hwf.2.2.2.1
              have hmem' := List.mem_cons.mpr (show _ = p ∨ _ ∈ ts' from
                (List.mem_cons.mp hmem).imp_right (fun hm => hpre.sublist.subset hm))
              exact .cyclicResBorrow rfl hτ hb₀ hmem' ((hf.toCompat hD hfwf).trans hc) hview hwτ
          | bot hτ hc => exact .bot hτ (hc.subtype_of_le hD hΓwf hstep hwf)
          | mutBorrowDeadRight hτ hdead hc =>
              exact .mutBorrowDeadRight hτ hdead (hc.subtype_of_le hD hΓwf hstep hwf)
          | shrBorrowDeadRight hτ hdead hc =>
              exact .shrBorrowDeadRight hτ hdead (hc.subtype_of_le hD hΓwf hstep hwf)
          | mutLoanRight hτ hinner =>
              refine .mutLoanRight hτ ?_
              exact ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega)
                (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self _ _))
                (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self _ _)) hwf hgk hinner
          | shrLoanRight hτ hinner =>
              exact .shrLoanRight hτ
                (ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega) hΓΓ' hWfΓ' hwf hgk hinner)
          | symbolicElim hv _ _ | symbolicSubtype hv _ _ | ifThenElseTrue hv _ _ _ _
          | ifThenElseFalse hv _ _ _ _ | ifThenElseElim hv _ _ | ifThenElseKnownElim hv _ _ =>
              cases hv
          | ifThenElseKnownIntroTrue hτ hg hinner hc hw =>
              exact .ifThenElseKnownIntroTrue hτ hg (ihFuel _ _ (by
                rw [hτ] at hsize
                simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
                omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
          | ifThenElseKnownIntroFalse hτ hg hinner hc hw =>
              exact .ifThenElseKnownIntroFalse hτ hg (ihFuel _ _ (by
                rw [hτ] at hsize
                simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
                omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
          | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
          | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
          | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
          | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resLoan hv | resBorrow hv
          | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv
          | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
          | botEnter hv | shrLoanLeft hv | adt hv | cons hv => cases hv
    case activatedResLoanRight =>
      intro Α Λ S₀ v v' α β p c f hv hd hpc hcf ht fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v'
      exact .activatedResLoanSkip rfl hshared
    case activatedResBorrowRight =>
      intro Α Λ S₀ v v' α β p f hv hd ht fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v'
      exact .activatedResBorrowSkip rfl hshared
    case activatedResLoan =>
      intro Α Λ S₀ v v' l l' α α' β β' p p' c c' f f' hv hv' hs hd hi ht ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v; subst v'
      have hpayload := hshared.activatedLoan_payload_aux rfl hwf
      exact .activatedResLoanSkip rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf.2.2.1 (hgk.child (e := .loan) rfl) hpayload)
    case activatedResBorrow =>
      intro Α Λ S₀ v v' b b' α α' β β' p p' f f' hv hv' hs hi ht ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v; subst v'
      have hpayload := hshared.activatedBorrow_payload_aux hD rfl hwf
      exact .activatedResBorrowSkip rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf.2.1 (hgk.child (e := .loan) rfl) hpayload)
    case activatedResLoanLeft =>
      intro Α Λ S₀ v v' l α β p c f hv hf hd hi ht ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      exact ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf.2.2.1 (hgk.child (e := .loan) rfl)
        (hshared.activatedLoan_payload_aux rfl hwf)
    case activatedResBorrowLeft =>
      intro Α Λ S₀ v v' b α β p f hv hd hi ht ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      exact ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf.2.1 (hgk.child (e := .loan) rfl)
        (hshared.activatedBorrow_payload_aux hD rfl hwf)
    case literalValue =>
      intro Α Λ S₀ v v' l hv hv' fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.lit none ⟨true, l⟩) (.lit none ⟨false, l⟩) :=
        .literalValue rfl rfl
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | ifThenElseKnownIntroTrue hτ hg' hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg' (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg' hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg' (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
      | mutBorrowDeadRight hτ hdead hview =>
          exact .mutBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdead hview =>
          exact .shrBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | lit hv hτ hres =>
          cases hv
          exact .lit rfl hτ hres
      | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
      | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
      | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resLoan hv | resBorrow hv
      | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
      | botEnter hv | shrLoanLeft hv | adt hv | cons hv | symbolicElim hv
      | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv | ifThenElseElim hv
      | ifThenElseKnownElim hv =>
          cases hv
    case symbolicElim =>
      intro Α Λ S₀ v v' s l hv hv' fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.lit (some (s, true)) l) (.lit (some (s, false)) l) :=
        .symbolicElim rfl rfl
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | ifThenElseKnownIntroTrue hτ hg' hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg' (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg' hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg' (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
      | mutBorrowDeadRight hτ hdead hview =>
          exact .mutBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdead hview =>
          exact .shrBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | symbolicElim hv hτ hinner =>
          cases hv
          exact .symbolicElim rfl hτ hinner
      | symbolicSubtype hv hτ hinner =>
          cases hv
          exact .symbolicSubtype rfl hτ hinner
      | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
      | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
      | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resLoan hv | resBorrow hv
      | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
      | botEnter hv | shrLoanLeft hv | adt hv | cons hv | lit hv | ifThenElseTrue hv
      | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv =>
          cases hv
    case symbolicSubtype =>
      intro Α Λ S₀ v v' s vis l l' hv hv' hsubInner ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.lit (some (s, vis)) l) (.lit (some (s, vis)) l') :=
        .symbolicSubtype rfl rfl hsubInner
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | ifThenElseKnownIntroTrue hτ hg' hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg' (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg' hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg' (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
      | mutBorrowDeadRight hτ hdead hview =>
          exact .mutBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdead hview =>
          exact .shrBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | symbolicElim hv hτ hinner =>
          cases hv
          exact .symbolicElim rfl hτ
            (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' trivial
              Value.GuardsKnown.lit_none hinner)
      | symbolicSubtype hv hτ hinner =>
          cases hv
          exact .symbolicSubtype rfl hτ
            (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' trivial
              Value.GuardsKnown.lit_none hinner)
      | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
      | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
      | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resLoan hv | resBorrow hv
      | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
      | botEnter hv | shrLoanLeft hv | adt hv | cons hv | lit hv | ifThenElseTrue hv
      | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv =>
          cases hv
    case ifThenElse =>
      intro Α Λ S₀ src tgt v v' s b τ₀ τ₀' hsrc htgt hsubInner hbc ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst hsrc
      have hg : S₀.guard s = some b := hgk.head
      have hgkInner : Value.GuardsKnown S₀ v := hgk.child (e := .ifThenElse) rfl
      subst htgt
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.ifThenElse s b v τ₀) (.ifThenElse s b v' τ₀') :=
        .ifThenElse rfl rfl hsubInner hbc
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | ifThenElseKnownIntroTrue hτ hg' hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg' (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg' hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg' (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
      | mutBorrowDeadRight hτ hdead hview =>
          exact .mutBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdead hview =>
          exact .shrBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | ifThenElseTrue hv hτ hinner hres hwT =>
          cases hv
          subst hτ
          obtain ⟨hc, -, hw₁⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hwT
          exact .ifThenElseKnownElim rfl hg
            (.ifThenElseKnownIntroTrue rfl hg (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' hwf.1 hgkInner hinner) hc hw₁)
      | ifThenElseFalse hv hτ hres hinner hwT =>
          cases hv
          subst hτ
          obtain ⟨hc, hw₀, -⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hwT
          exact .ifThenElseKnownElim rfl hg
            (.ifThenElseKnownIntroFalse rfl hg (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' hwf.1 hgkInner hinner) hc hw₀)
      | ifThenElseElim hv hinner hres =>
          cases hv
          exact .ifThenElseKnownElim rfl hg (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' hwf.1 hgkInner hinner)
      | ifThenElseKnownElim hv hg' hinner =>
          cases hv
          exact .ifThenElseKnownElim rfl hg (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' hwf.1 hgkInner hinner)
      | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
      | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
      | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resLoan hv | resBorrow hv
      | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
      | botEnter hv | shrLoanLeft hv | adt hv | cons hv | lit hv | symbolicElim hv
      | symbolicSubtype hv =>
          cases hv
    case ifThenElseElim =>
      intro Α Λ S₀ src v v' s b τ₀ hsrc hsubInner hbc ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst hsrc
      have hg : S₀.guard s = some b := hgk.head
      have hgkInner : Value.GuardsKnown S₀ v := hgk.child (e := .ifThenElse) rfl
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.ifThenElse s b v τ₀) v' :=
        .ifThenElseElim rfl hsubInner hbc
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | ifThenElseKnownIntroTrue hτ hg' hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg' (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg' hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg' (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
      | mutBorrowDeadRight hτ hdead hview =>
          exact .mutBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdead hview =>
          exact .shrBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | ifThenElseTrue hv hτ hinner hres hwT =>
          cases hv
          subst hτ
          obtain ⟨hc, -, hw₁⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hwT
          exact .ifThenElseKnownIntroTrue rfl hg (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' hwf.1 hgkInner hinner) hc hw₁
      | ifThenElseFalse hv hτ hres hinner hwT =>
          cases hv
          subst hτ
          obtain ⟨hc, hw₀, -⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hwT
          exact .ifThenElseKnownIntroFalse rfl hg (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' hwf.1 hgkInner hinner) hc hw₀
      | ifThenElseElim hv hinner hres =>
          cases hv
          exact (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' hwf.1 hgkInner hinner)
      | ifThenElseKnownElim hv hg' hinner =>
          cases hv
          exact (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' hwf.1 hgkInner hinner)
      | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
      | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
      | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resLoan hv | resBorrow hv
      | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
      | botEnter hv | shrLoanLeft hv | adt hv | cons hv | lit hv | symbolicElim hv
      | symbolicSubtype hv =>
          cases hv
    case ifThenElseKnownElim =>
      intro Α Λ S₀ src v v' s b τ₀ hsrc hg₀ hsubInner ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst hsrc
      have hg : S₀.guard s = some b := hgk.head
      have hgkInner : Value.GuardsKnown S₀ v := hgk.child (e := .ifThenElse) rfl
      have hsubSelf : Subtype D Δ Γ Α Λ S₀
          (.ifThenElse s b v τ₀) v' :=
        .ifThenElseKnownElim rfl hg₀ hsubInner
      cases hshared with
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | resBorrowDeadRight ht hi =>
          exact .resBorrowDeadRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' hwf hgk hi)
      | ifThenElseKnownIntroTrue hτ hg' hinner hc hw =>
          exact .ifThenElseKnownIntroTrue hτ hg' (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
      | ifThenElseKnownIntroFalse hτ hg' hinner hc hw =>
          exact .ifThenElseKnownIntroFalse hτ hg' (ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.ifThenElse.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner) hc hw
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
            hwf hgk hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Value.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' hwf hgk hinner
      | mutBorrowDeadRight hτ hdead hview =>
          exact .mutBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | shrBorrowDeadRight hτ hdead hview =>
          exact .shrBorrowDeadRight hτ hdead (hview.subtype_of_le hD hΓwf hsubSelf hwf)
      | ifThenElseTrue hv hτ hinner hres hwT =>
          cases hv
          subst hτ
          obtain ⟨hc, -, hw₁⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hwT
          exact .ifThenElseKnownIntroTrue rfl hg (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' hwf.1 hgkInner hinner) hc hw₁
      | ifThenElseFalse hv hτ hres hinner hwT =>
          cases hv
          subst hτ
          obtain ⟨hc, hw₀, -⟩ := BC.Value.WellFormed.ifThenElse_iff.mp hwT
          exact .ifThenElseKnownIntroFalse rfl hg (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' hwf.1 hgkInner hinner) hc hw₀
      | ifThenElseElim hv hinner hres =>
          cases hv
          exact (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' hwf.1 hgkInner hinner)
      | ifThenElseKnownElim hv hg' hinner =>
          cases hv
          exact (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' hwf.1 hgkInner hinner)
      | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
      | deadMutBorrowSkip hv | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
      | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
      | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resLoan hv | resBorrow hv
      | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
      | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
      | botEnter hv | shrLoanLeft hv | adt hv | cons hv | lit hv | symbolicElim hv
      | symbolicSubtype hv =>
          cases hv
    case ifThenElseKnownIntro =>
      intro Α Λ S₀ v v' tgt s b τ₀' htgt hg hsubInner hc hw hvalid ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared
      subst htgt
      exact .ifThenElseKnownElim rfl hg (ih fuel Γ' τ hsize hΓΓ' hWfΓ' hwf hgk hshared)
    case resLoan => intros; trivial
    case resBorrow => intros; trivial
    case cyclicResLoan => intros; trivial
    case cyclicResBorrow => intros; trivial
    case activatedResLoan => intros; trivial
    case activatedResBorrow => intros; trivial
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
    case ifThenElse => intros; trivial
  exact key hΓwf hsub (sizeOf τ + 1) Γ' τ (by omega) hΓΓ' hWfΓ' hwf hgk hshared

/-- Shared-view preservation obligation, dependent on the conditional-elimination
case of the structural core. The stored-view chain theorem above remains valid
when its preservation steps are supplied. -/
theorem SharedSubtypeVT.subtype {Δ : TyVarCtx} {Γ : LftCtx} {S : SymbolFacts}
    {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ S Α allowDead)
    (hguard : Value.GuardsKnown S v)
    (hshared : SharedSubtypeVT D Δ Γ S v τ)
    (hsub : Subtype D Δ Γ Α Λ S v v') :
    SharedSubtypeVT D Δ Γ S v' τ :=
  SharedSubtypeVT.subtype_structural hD
    (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ)
    hwf.to_allowDead hguard hshared hsub

theorem SharedSubtypeVT.subtype_of_le {Δ : TyVarCtx} {Γ Γ' Γwf : LftCtx} {S : SymbolFacts}
    {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : v.WellFormed D Δ Γwf S Α allowDead)
    (hguard : Value.GuardsKnown S v)
    (hshared : SharedSubtypeVT D Δ Γ' S v τ)
    (hsub : Subtype D Δ Γ Α Λ S v v') :
    SharedSubtypeVT D Δ Γ' S v' τ :=
  SharedSubtypeVT.subtype_structural hD
    hΓΓ' hΓwf hWfΓ' hwf.to_allowDead hguard hshared hsub
end BorrowCheck.LLBCA

end

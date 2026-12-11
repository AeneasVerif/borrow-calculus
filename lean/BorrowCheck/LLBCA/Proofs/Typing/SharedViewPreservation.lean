/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedViewPreservation — LLBCα subtyping
  shared-view preservation obligations for well-formed values.

  `SharedSubtypeVT.subtype` and `SharedSubtypeVT.subtype_of_le` transport a
  shared view along a `Subtype` step, via the structural core
  `SharedSubtypeVT.subtype_structural` and the stored-view chain
  `SharedSubtypeVT.chain_from_stored_view`. At `Subtype-IfThenElse` the stored
  alternative only has to stay compatible with the inactive branch of the
  view, which BC subtyping preserves. The stored-view chain is conditional.

  Transport of plain well-formedness along the same `Subtype` step is a separate
  statement that needs none of the shared-subtyping theory; it lives in
  `Typing/WellFormedSubtype.lean`, which this module imports and re-exports.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem resLoanRight_rank {τ p c f : BC.Ty} {α β : Option BC.LftVar}
    (ht : τ = .resLoan α p c β f) :
    sizeOf (BC.Ty.mutLoan β f) < sizeOf τ := by
  subst ht
  cases α with
  | none => simp; omega
  | some α => simp; omega

theorem resBorrowRight_rank {τ p f : BC.Ty} {α β : Option BC.LftVar}
    (ht : τ = .resBorrow α p β f) :
    sizeOf (BC.Ty.mutBorrow β f p) < sizeOf τ := by
  subst ht
  cases α with
  | none => simp; omega
  | some α => simp; omega

/-- `resLoanRight_rank` for coerced lifetimes, stated with `BC.LftVar.ofOpt` (the
    form `decreasing_by` normalizes the coerced lifetimes to). -/
theorem resLoanRight_rank_ofOpt {τ p c f : BC.Ty} {α β : Option Lifetime}
    (ht : τ = .resLoan (α >>= fun a => pure (BC.LftVar.free a)) p c
      (β >>= fun a => pure (BC.LftVar.free a)) f) :
    sizeOf (BC.Ty.mutLoan (BC.LftVar.ofOpt β) f) < sizeOf τ := by
  simpa only [BC.LftVar.monadLift_eq_ofOpt] using resLoanRight_rank ht

/-- `resBorrowRight_rank` for coerced lifetimes (see `resLoanRight_rank_ofOpt`). -/
theorem resBorrowRight_rank_ofOpt {τ p f : BC.Ty} {α β : Option Lifetime}
    (ht : τ = .resBorrow (α >>= fun a => pure (BC.LftVar.free a)) p
      (β >>= fun a => pure (BC.LftVar.free a)) f) :
    sizeOf (BC.Ty.mutBorrow (BC.LftVar.ofOpt β) f p) < sizeOf τ := by
  simpa only [BC.LftVar.monadLift_eq_ofOpt] using resBorrowRight_rank ht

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

theorem SharedSubtypeVT.chain_from_stored_view_retarget {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Γwf : LftCtx}
    {Α Αw : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {views : List BC.Ty}
    {vl : List Value} {v₀ v_f : Value}
    {τ_view τ : BC.Ty} (hHL₀ : v₀.HiddenLive Γwf)
    (hlen : vl.length = views.length + 1)
    (hfirst : vl[0] = v₀)
    (hlast : vl[views.length] = v_f)
    (hsubs : ∀ i, (hi : i < views.length) →
      Subtype D Δ Γ Α (accumulatedLoanSet Λ vl i)
        (vl.get ⟨i, by rw [hlen]; omega⟩)
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩))
    (htos : ∀ i, (hi : i < views.length) →
      (vl.get ⟨i + 1, by rw [hlen]; omega⟩).toBC =
        views.get ⟨i, hi⟩)
    (hsteps : ∀ {ad : Bool} (i : Nat), (hi : i < views.length) →
      (vl.get ⟨i, by rw [hlen]; omega⟩).HiddenLive Γwf →
      Value.WellFormed D Δ Γwf Αw
        (vl.get ⟨i, by rw [hlen]; omega⟩) ad →
      SharedSubtypeVT D Δ Γ'
        (vl.get ⟨i, by rw [hlen]; omega⟩) τ →
      SharedSubtypeVT D Δ Γ'
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩) τ)
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hret : ∀ β ∈ Α, BC.LftDead Γwf β ∨ ∃ γ ∈ Αw, BC.LftLe Γwf β γ)
    (hwf₀ : v₀.WellFormed D Δ Γwf Αw allowDead)
    (hmem : τ_view ∈ views)
    (hanchor : ∀ {w : Value} {ad : Bool}, w.WellFormed D Δ Γwf Αw ad →
      w.toBC = τ_view → SharedSubtypeVT D Δ Γ' w τ) :
    SharedSubtypeVT D Δ Γ' v_f τ := by
  have hHLs : ∀ i, (hi : i ≤ views.length) →
      (vl.get ⟨i, by rw [hlen]; omega⟩).HiddenLive Γwf := by
    intro i hi
    induction i with
    | zero =>
        simp only [List.get_eq_getElem, hfirst]
        exact hHL₀
    | succ i ih =>
        exact fun η hη => ih (Nat.le_of_succ_le hi) η
          ((hsubs i (Nat.lt_of_succ_le hi)).hidden_subset η hη)
  have hwfs : ∀ i, (hi : i ≤ views.length) →
      Value.WellFormed D Δ Γwf Αw
        (vl.get ⟨i, by rw [hlen]; omega⟩) true := by
    intro i hi
    induction i with
    | zero =>
        simpa [hfirst] using hwf₀.to_allowDead
    | succ i ih =>
        exact Value.WellFormed.subtype_of_le_retarget hD hΓwf hret
          (ih (Nat.le_of_succ_le hi))
          (hsubs i (Nat.lt_of_succ_le hi)) (hHLs i (Nat.le_of_succ_le hi))
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  have hto := htos j hj
  have hviewEq : views[j] = τ_view := hget
  have htoView :
      (vl.get ⟨j + 1, by rw [hlen]; omega⟩).toBC = τ_view := by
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
        · exact hsteps k (by omega) (hHLs k (by omega))
            (hwfs k (by omega))
            (ih (by omega) (by omega))
  have hfinal := hafter views.length (by omega) (Nat.le_refl _)
  simpa only [List.get_eq_getElem, hlast] using hfinal

/-- `SharedSubtypeVT.chain_from_stored_view_retarget` with `Αw = Α`. -/
theorem SharedSubtypeVT.chain_from_stored_view {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' Γwf : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {views : List BC.Ty}
    {vl : List Value} {v₀ v_f : Value}
    {τ_view τ : BC.Ty} (hHL₀ : v₀.HiddenLive Γwf)
    (hlen : vl.length = views.length + 1)
    (hfirst : vl[0] = v₀)
    (hlast : vl[views.length] = v_f)
    (hsubs : ∀ i, (hi : i < views.length) →
      Subtype D Δ Γ Α (accumulatedLoanSet Λ vl i)
        (vl.get ⟨i, by rw [hlen]; omega⟩)
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩))
    (htos : ∀ i, (hi : i < views.length) →
      (vl.get ⟨i + 1, by rw [hlen]; omega⟩).toBC =
        views.get ⟨i, hi⟩)
    (hsteps : ∀ {ad : Bool} (i : Nat), (hi : i < views.length) →
      (vl.get ⟨i, by rw [hlen]; omega⟩).HiddenLive Γwf →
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
      w.toBC = τ_view → SharedSubtypeVT D Δ Γ' w τ) :
    SharedSubtypeVT D Δ Γ' v_f τ :=
  SharedSubtypeVT.chain_from_stored_view_retarget hD hHL₀ hlen hfirst hlast hsubs htos
    hsteps hΓwf (fun β hβ => Or.inr ⟨β, hβ, BC.LftLe.refl⟩) hwf₀ hmem hanchor
/-- `CompatType.subtype` specialised to the shape used throughout the
    structural lemma below: the target's well-formedness and the source's
    deep constructor-indexing are both derivable from the source's. -/
private theorem CompatType.subtype_of_le {Δ : TyVarCtx} {Γ Γwf : LftCtx}
    {Α Αw : BC.LftSet} {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hret : ∀ β ∈ Α, BC.LftDead Γwf β ∨ ∃ γ ∈ Αw, BC.LftLe Γwf β γ)
    {v v' : Value} {τ : BC.Ty}
    (hcompat : CompatType D v τ)
    (hsub : Subtype D Δ Γ Α Λ v v')
    (hwf : v.WellFormed D Δ Γwf Αw true) (hHL : v.HiddenLive Γwf) :
    CompatType D v' τ :=
  hcompat.subtype hD hsub hwf
    (Value.WellFormed.subtype_of_le_retarget hD hΓwf hret hwf hsub hHL)

private theorem activatedLoan_payload_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {ad : Bool} {α β : Option Lifetime}
    {p c f : BC.Ty} {v : Value}
    (hD : D.WellFormed)
    (hw : (Value.activatedResLoan α p c β f v).WellFormed D Δ Γ Α ad) :
    BC.Compat D v.toBC (Value.activatedResLoan α p c β f v).toBC := by
  have hr := BC.Ty.WellFormedL.resLoan_iff.mp hw.2.1.toL
  apply BC.Compat.ofShapeRec hw.2.2.1.toBC hw.toBC (hw.2.2.1.weak hD).toBC_closed
    (hw.weak hD).toBC_closed
  have he := hw.2.2.2.toShape
  simp only [BC.Ty.shape] at he
  simpa only [Value.toBC, BC.Ty.shape] using
    he.trans (hr.1.symm.trans hr.2.1).toShape.symm

private theorem activatedBorrow_payload_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {ad : Bool} {α β : Option Lifetime}
    {p f : BC.Ty} {v : Value}
    (hD : D.WellFormed)
    (hw : (Value.activatedResBorrow α p β f v).WellFormed D Δ Γ Α ad) :
    BC.Compat D v.toBC (Value.activatedResBorrow α p β f v).toBC := by
  apply BC.Compat.ofShapeRec hw.2.1.toBC hw.toBC (hw.2.1.weak hD).toBC_closed
    (hw.weak hD).toBC_closed
  simpa only [Value.toBC, BC.Ty.shape] using hw.2.2.toShape

/- The loan payload eliminator uses generic reserved-right directly. The
   borrow eliminator remains conditional at live reservation lifetimes. -/
private theorem SharedSubtypeVT.activatedLoan_payload_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {source : Value} {τ : BC.Ty}
    (hD : D.WellFormed) (h : SharedSubtypeVT D Δ Γ source τ) :
    ∀ {α β : Option Lifetime} {p c f : BC.Ty} {v : Value}
      {Γwf : LftCtx} {Α : BC.LftSet} {ad : Bool},
      source = .activatedResLoan α p c β f v →
      source.WellFormed D Δ Γwf Α ad → SharedSubtypeVT D Δ Γ v τ := by
  induction h with
  | activatedResLoan hv ht hd hp hc hi ih =>
      intro α β p c f v Γwf Α ad he hw
      subst hv
      cases he
      have ho := SharedSubtypeVT.wellFormedWF hD hw (.activatedResLoan rfl ht hd hp hc hi)
      subst ht
      obtain ⟨hpc, hpf, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp ho
      exact .resLoanDeadRight rfl hd hpc (hpc.symm.trans hpf) hi
  | activatedResLoanSkip hv hi ih =>
      intro α β p c f v Γwf Α ad he hw
      subst hv
      cases he
      exact hi
  | resLoanDeadRight ht hd hpc hcf hi ih =>
      intro α β p c f v Γwf Α ad he hw
      exact .resLoanDeadRight ht hd hpc hcf (ih he hw)
  | resBorrowRight ht hi ih =>
      intro α β p c f v Γwf Α ad he hw
      exact .resBorrowRight ht (ih he hw)
  | mutLoanRight ht hi ih =>
      intro α β p c f v Γwf Α ad he hw
      exact .mutLoanRight ht (ih he hw)
  | shrLoanRight ht hi ih =>
      intro α β p c f v Γwf Α ad he hw
      exact .shrLoanRight ht (ih he hw)
  | bot ht hc =>
      intro α β p c f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .bot ht ((activatedLoan_payload_compat hD hw).trans hc)
  | mutBorrowDeadRight ht hdeadR hc =>
      intro α β p c f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .mutBorrowDeadRight ht hdeadR ((activatedLoan_payload_compat hD hw).trans hc)
  | shrBorrowDeadRight ht hdeadR hc =>
      intro α β p c f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .shrBorrowDeadRight ht hdeadR ((activatedLoan_payload_compat hD hw).trans hc)
  | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | box hv | adt hv | folded hv | cons hv | variants hv
      | consVariants hv
  | variantsAdt hv | variantsCons hv
  | botBot hv | botEnter hv | deadMutBorrowEnter hv | deadShrBorrowEnter hv | shrLoanLeft hv | symbolicElim hv | symbolicSubtype hv
  | ifThenElseTrue hv | ifThenElseFalse hv | fnPtr hv =>
      intro α β p c f v Γwf Α ad he hw
      rw [hv] at he
      cases he

private theorem SharedSubtypeVT.activatedBorrow_payload_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {source : Value} {τ : BC.Ty}
    (hD : D.WellFormed) (h : SharedSubtypeVT D Δ Γ source τ) :
    ∀ {α β : Option Lifetime} {p f : BC.Ty} {v : Value}
      {Γwf : LftCtx} {Α : BC.LftSet} {ad : Bool},
      source = .activatedResBorrow α p β f v →
      source.WellFormed D Δ Γwf Α ad → SharedSubtypeVT D Δ Γ v τ := by
  induction h with
  | activatedResBorrow hv ht hi ih =>
      intro α β p f v Γwf Α ad he hw
      subst hv
      cases he
      exact .resBorrowRight ht hi
  | activatedResBorrowSkip hv hi ih =>
      intro α β p f v Γwf Α ad he hw
      subst hv
      cases he
      exact hi
  | resLoanDeadRight ht hd hpc hcf hi ih =>
      intro α β p f v Γwf Α ad he hw
      exact .resLoanDeadRight ht hd hpc hcf (ih he hw)
  | resBorrowRight ht hi ih =>
      intro α β p f v Γwf Α ad he hw
      exact .resBorrowRight ht (ih he hw)
  | mutLoanRight ht hi ih =>
      intro α β p f v Γwf Α ad he hw
      exact .mutLoanRight ht (ih he hw)
  | shrLoanRight ht hi ih =>
      intro α β p f v Γwf Α ad he hw
      exact .shrLoanRight ht (ih he hw)
  | bot ht hc =>
      intro α β p f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .bot ht ((activatedBorrow_payload_compat hD hw).trans hc)
  | mutBorrowDeadRight ht hdeadR hc =>
      intro α β p f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .mutBorrowDeadRight ht hdeadR ((activatedBorrow_payload_compat hD hw).trans hc)
  | shrBorrowDeadRight ht hdeadR hc =>
      intro α β p f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .shrBorrowDeadRight ht hdeadR ((activatedBorrow_payload_compat hD hw).trans hc)
  | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResLoanSkip hv | box hv | adt hv | folded hv | cons hv | variants hv
      | consVariants hv
  | variantsAdt hv | variantsCons hv
  | botBot hv | botEnter hv | deadMutBorrowEnter hv | deadShrBorrowEnter hv | shrLoanLeft hv | symbolicElim hv | symbolicSubtype hv
  | ifThenElseTrue hv | ifThenElseFalse hv | fnPtr hv =>
      intro α β p f v Γwf Α ad he hw
      rw [hv] at he
      cases he

private theorem SharedSubtypeVT.subtype_structural {Δ : TyVarCtx} {Γ Γ' Γwf : LftCtx}
    {Α Αw : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hret : ∀ β ∈ Α, BC.LftDead Γwf β ∨ ∃ γ ∈ Αw, BC.LftLe Γwf β γ)
    (hwf : v.WellFormed D Δ Γwf Αw true)
    (hshared : SharedSubtypeVT D Δ Γ' v τ)
    (hsub : Subtype D Δ Γ Α Λ v v') (hHL : v.HiddenLive Γwf) :
    SharedSubtypeVT D Δ Γ' v' τ := by
  have key : ∀ {Γ Γwf : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value},
      BC.Ctx.Le Γ Γwf →
      Subtype D Δ Γ Α Λ v v' →
      ∀ fuel (Γ' : LftCtx) (τ : BC.Ty),
      sizeOf τ < fuel →
      BC.Ctx.Le Γ Γ' →
      BC.Ctx.Le Γwf Γ' →
      ∀ Αw : BC.LftSet, (∀ β ∈ Α, BC.LftDead Γwf β ∨ ∃ γ ∈ Αw, BC.LftLe Γwf β γ) →
      v.HiddenLive Γwf → v.WellFormed D Δ Γwf Αw true →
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
      (motive := fun Α _ v v' _ =>
        ∀ fuel (Γ' : LftCtx) (τ : BC.Ty), sizeOf τ < fuel →
          BC.Ctx.Le Γ Γ' →
          BC.Ctx.Le Γwf Γ' →
          ∀ Αw : BC.LftSet, (∀ β ∈ Α, BC.LftDead Γwf β ∨ ∃ γ ∈ Αw, BC.LftLe Γwf β γ) →
          v.HiddenLive Γwf → v.WellFormed D Δ Γwf Αw true →
          SharedSubtypeVT D Δ Γ' v τ → SharedSubtypeVT D Δ Γ' v' τ)
    case refl =>
      intro Α Λ v v' hv fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v'
      exact hshared
    case fnPtr =>
      intro Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' hshape hsubFn fuel
      have hsubWhole : Subtype D Δ Γ Α Λ v v' := .fnPtr hv hv' hshape hsubFn
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      cases hshared with
      | fnPtr hv hτ hs =>
          /- The view is anchored on the pinned initial visible type, which
             `Subtype-FnPtr` does not change. -/
          cases hv
          exact .fnPtr rfl hτ hs
      | symbolicElim hv _ _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | box hv _ _ => simp at hv
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubWhole hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubWhole hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubWhole hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case transRule =>
      intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
        fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      have hshared₁ :=
        ih₀₁ fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      have hwf₁ :=
        Value.WellFormed.subtype_of_le_retarget hD hΓwf hret hwf h₀₁ hHL
      exact ih₁₂ fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret
        (fun η hη => hHL η (h₀₁.hidden_subset η hη)) hwf₁ hshared₁
    case literalValue =>
      intro Α Λ v v' lit hv hv' fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      cases hshared with
      | lit hsource hτ hs =>
          cases hsource
          exact .lit rfl hτ hs
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret (.literalValue (Λ := Λ) rfl rfl) hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret (.literalValue (Λ := Λ) rfl rfl) hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret (.literalValue (Λ := Λ) rfl rfl) hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | tuple hv _ _ _ => simp at hv
      | box hv _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case symbolicElim =>
      intro Α Λ v v' s v_lit hv hv' fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      cases hshared with
      | fnPtr hv _ => simp at hv
      | symbolicElim hsource hτ hs =>
          cases hsource
          exact .symbolicElim rfl hτ hs
      | symbolicSubtype hsource hτ hs =>
          cases hsource
          exact .symbolicSubtype rfl hτ hs
      | lit hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret (.symbolicElim (Λ := Λ) rfl rfl) hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret (.symbolicElim (Λ := Λ) rfl rfl) hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret (.symbolicElim (Λ := Λ) rfl rfl) hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | tuple hv _ _ _ => simp at hv
      | box hv _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case symbolicSubtype =>
      intro Α Λ v v' s vis v_lit v'_lit hv hv' hsubLit ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      cases hshared with
      | fnPtr hv _ => simp at hv
      | symbolicElim hsource hτ hs =>
          cases hsource
          exact .symbolicElim rfl hτ
            (ih _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret hHL (by trivial) hs)
      | symbolicSubtype hsource hτ hs =>
          cases hsource
          exact .symbolicSubtype rfl hτ
            (ih _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret hHL (by trivial) hs)
      | lit hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret (.symbolicSubtype rfl rfl hsubLit) hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret (.symbolicSubtype rfl rfl hsubLit) hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret (.symbolicSubtype rfl rfl hsubLit) hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | tuple hv _ _ _ => simp at hv
      | box hv _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case ifThenElse =>
      intro Α Λ source target v v' s b τ_i_0 τ₁ τ'₁ hsrc htgt hsubInner hτ ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst source
      subst target
      cases hshared with
      | ifThenElseTrue hsource hτ' hs hc =>
          cases hsource
          subst hτ'
          exact .ifThenElseTrue rfl rfl
            (ih (fuel + 1) Γ' _ (by
              simp only [BC.Ty.ifThenElse.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ' Αw hret hHL hwf.1 hs)
            hc
      | ifThenElseFalse hsource hτ' hc hs =>
          cases hsource
          subst hτ'
          exact .ifThenElseFalse rfl rfl hc
            (ih (fuel + 1) Γ' _ (by
              simp only [BC.Ty.ifThenElse.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ' Αw hret hHL hwf.1 hs)
      | lit hv _ _ => simp at hv
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | bot hτ' hcompat =>
          exact .bot hτ' (hcompat.subtype_of_le hD hΓwf hret (.ifThenElse rfl rfl hsubInner hτ) hwf hHL)
      | mutBorrowDeadRight hτ' hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ' hdeadR (hcompat.subtype_of_le hD hΓwf hret (.ifThenElse rfl rfl hsubInner hτ) hwf hHL)
      | shrBorrowDeadRight hτ' hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ' hdeadR (hcompat.subtype_of_le hD hΓwf hret (.ifThenElse rfl rfl hsubInner hτ) hwf hHL)
      | mutLoanRight hτ' hinner =>
          refine .mutLoanRight hτ' ?_
          exact ihFuel _ _ (by
            rw [hτ'] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ' hinner =>
          refine .shrLoanRight hτ' ?_
          exact ihFuel _ _ (by
            rw [hτ'] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | tuple hv _ _ _ => simp at hv
      | box hv _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case mutBorrow =>
      intro Α Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c
        hv hv' hα hpromise hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | mutBorrow hsource hτ hge hcompat hinner =>
          injection hsource
          subst_vars
          refine .mutBorrow rfl rfl hge hcompat ?_
          exact ih (fuel + 1) Γ' _ (by
            simp only [BC.Ty.mutBorrow.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ'
            _ (BC.LftSet.filterLe_ctxLe_retarget_to hΓwf hret) hHL hwf.2.2.2.1 hinner
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              hret (.mutBorrow rfl rfl hα hpromise hsubInner) hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf
              hret (.mutBorrow rfl rfl hα hpromise hsubInner) hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf
              hret (.mutBorrow rfl rfl hα hpromise hsubInner) hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case deadMutBorrow =>
      intro Α Λ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v? hv hv' hα
        hpromise hcurrent fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?)
          (.deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c v?) :=
        .deadMutBorrow rfl rfl hα hpromise hcurrent
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | deadMutBorrow hsource hτ hge hpromise' hcurrent' =>
          /- The view only reads the pinned initial views, which
             `Subtype-DeadMutableBorrow` keeps; the view lifetime is dead, being
             below the dead retained lifetime, hence below any lifetime. -/
          cases hsource
          exact .deadMutBorrow rfl hτ
            (BC.LftLe.deadLe (BC.LftDead.leDead (hWfΓ'.lftDead (Value.WellFormed.deadMutBorrow_iff.mp hwf).2.1) hge))
            hpromise' hcurrent'
      | bot hτ hcompat => exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat => exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat => exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hsource hinner =>
          cases hsource
          exact .deadMutBorrowEnter rfl hinner
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
      | folded hv _ _ => simp at hv
    case deadMutBorrowValue =>
      intro Α Λ v v' v_inner w_inner α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c hv hv' hα
        hpromise hcurrent hsubInner hforget hinnerCompat ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v_inner))
          (.deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c (some w_inner)) :=
        .deadMutBorrowValue rfl rfl hα hpromise hcurrent hsubInner hforget hinnerCompat
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | deadMutBorrow hsource hτ hge hpromise' hcurrent' =>
          /- The view only reads the pinned initial views, which
             `Subtype-DeadMutableBorrow` keeps; the view lifetime is dead, being
             below the dead retained lifetime, hence below any lifetime. -/
          cases hsource
          exact .deadMutBorrow rfl hτ
            (BC.LftLe.deadLe (BC.LftDead.leDead (hWfΓ'.lftDead (Value.WellFormed.deadMutBorrow_iff.mp hwf).2.1) hge))
            hpromise' hcurrent'
      | bot hτ hcompat => exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat => exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat => exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hsource hinner =>
          cases hsource
          obtain ⟨-, -, -, -, -, -, -, -, -, hwfInner⟩ := hwf
          exact .deadMutBorrowEnter rfl
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwfInner hinner)
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case shrBorrow =>
      intro Α Λ v v' ℓ α₀ τ₀ α β τ_b τ'_b hv hv' hα hstored
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | shrBorrow hsource hτ hge hview =>
          injection hsource
          subst_vars
          exact .shrBorrow rfl rfl hge hview
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              hret (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored) hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf
              hret (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored) hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf
              hret (Subtype.shrBorrow (Λ := Λ) rfl rfl hα hstored) hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case deadShrBorrow =>
      intro Α Λ v v' α β τ₀ τ_b τ'_b v? hv hv' hα hstored
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.deadShrBorrow α τ₀ τ_b v?)
          (.deadShrBorrow β τ₀ τ'_b v?) :=
        .deadShrBorrow rfl rfl hα hstored
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | deadShrBorrow hsource hτ hge hview =>
          /- As for `Subtype-DeadMutableBorrow`: the view reads the unchanged pin. -/
          cases hsource
          exact .deadShrBorrow rfl hτ
            (BC.LftLe.deadLe (BC.LftDead.leDead (hWfΓ'.lftDead (Value.WellFormed.deadShrBorrow_iff.mp hwf).1) hge)) hview
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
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
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hsource hinner =>
          cases hsource
          exact .deadShrBorrowEnter rfl hinner
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
      | folded hv _ _ => simp at hv
    case deadShrBorrowValue =>
      intro Α Λ v v' v_inner w_inner α β τ₀ τ_b τ'_b hv hv' hα hstored
        hsubInner hforget hinnerCompat ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.deadShrBorrow α τ₀ τ_b (some v_inner))
          (.deadShrBorrow β τ₀ τ'_b (some w_inner)) :=
        .deadShrBorrowValue rfl rfl hα hstored hsubInner hforget hinnerCompat
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | deadShrBorrow hsource hτ hge hview =>
          /- As for `Subtype-DeadMutableBorrow`: the view reads the unchanged pin. -/
          cases hsource
          exact .deadShrBorrow rfl hτ
            (BC.LftLe.deadLe (BC.LftDead.leDead (hWfΓ'.lftDead (Value.WellFormed.deadShrBorrow_iff.mp hwf).1) hge)) hview
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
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
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hsource hinner =>
          cases hsource
          obtain ⟨-, -, -, -, -, -, hwfInner⟩ := hwf
          exact .deadShrBorrowEnter rfl
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwfInner hinner)
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case mutLoan =>
      intro Α Λ v v' vis vis' ℓ α₀ α β τ_f τs τs' hv hv' hα hprefix
        hseq hdead fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.mutLoan vis ℓ α₀ α τ_f τs)
          (.mutLoan vis' ℓ α₀ β τ_f τs') :=
        .mutLoan rfl rfl hα hprefix hseq hdead
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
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
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case cyclicMutLoan =>
      intro Α Λ v v' vis vis' ℓ Α_c α β τ_f τs τs' hv hv' hα hprefix
        hseq hdead fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
          (.cyclicMutLoan vis' ℓ Α_c β τ_f τs') :=
        .cyclicMutLoan rfl rfl hα hprefix hseq hdead
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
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
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case cyclicMutBorrow =>
      intro Α Λ v v' ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hv hv'
        hα hpromise hcurrent fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
          (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ'_p τ_c_0 τ'_c v_c) :=
        .cyclicMutBorrow rfl rfl hα hpromise hcurrent
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | cyclicMutBorrow hsource hτ hαB hpromiseS hsharedC =>
          /- As for `Subtype-DeadMutableBorrow`: the view reads the unchanged pins. -/
          cases hsource
          exact .cyclicMutBorrow rfl hτ
            (BC.LftLe.deadLe (BC.LftDead.leDead (hWfΓ'.lftDead hwf.2.1) hαB))
            hpromiseS hsharedC
      | pinnedMutBorrow hsource => cases hsource
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
    case pinnedMutBorrow =>
      intro Α Λ v v' ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c v_c hv hv' hβ
        hpromise hcurrent fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c)
          (.pinnedMutBorrow ℓ α₀ β'_c τ_p_0 τ'_p τ'_c v_c) :=
        .pinnedMutBorrow rfl rfl hβ hpromise hcurrent
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | cyclicMutBorrow hsource => cases hsource
      | pinnedMutBorrow hsource hτ hαB hpromiseS hsharedC =>
          /- The view reads the pin `τ_p_0` and the content, both unchanged. -/
          cases hsource
          exact .pinnedMutBorrow rfl hτ hαB hpromiseS hsharedC
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
    case virtualMutLoan =>
      intro Α Λ v v' v_inner v'_inner α₀ α β τ_f τs τs'
        hv hv' hα hprefix hsubInner hseq hbase hforget ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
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
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf.1 hinner)
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              hret (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                hbase hforget) hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf
              hret (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                hbase hforget) hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf
              hret (.virtualMutLoan rfl rfl hα hprefix hsubInner hseq
                hbase hforget) hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case fakeMutLoan =>
      intro Α Λ v v' v_inner v'_inner α β hv hv' hα hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | fakeMutLoan hsource hτ hge hinner =>
          injection hsource
          subst_vars
          exact .mutLoanRight rfl (.fakeMutLoanSkip rfl
            (ih (fuel + 1) (Γ'.killOpt _) _ (by
              simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
              omega)
              (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              Αw hret hHL hwf
              (hinner.mono (BC.Ctx.Le.kill_self Γ' _))))
      | fakeMutLoanSkip hsource hinner =>
          injection hsource
          subst_vars
          exact .fakeMutLoanSkip rfl
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hinner)
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf hret (.fakeMutLoan rfl rfl hα hsubInner) hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf hret (.fakeMutLoan rfl rfl hα hsubInner) hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf hret (.fakeMutLoan rfl rfl hα hsubInner) hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case virtualMutLoanDeadLeft =>
      intro Α Λ v v' v_inner α₀ α τ_f τs vl
        hv hdead hlen hfirst hlast hsubs htos ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.virtualMutLoan α₀ α v_inner τ_f τs) v' :=
        .virtualMutLoanDeadLeft vl rfl hdead
          hlen hfirst hlast hsubs htos
      have hHLs : ∀ i, (hi : i ≤ (τ_f :: τs).length) →
          (vl.get ⟨i, by rw [hlen]; omega⟩).HiddenLive Γwf := by
        intro i hi
        induction i with
        | zero =>
            simp only [List.get_eq_getElem, hfirst]
            exact hHL
        | succ i ihIndex =>
            exact fun η hη => ihIndex (Nat.le_of_succ_le hi) η
              ((hsubs i (Nat.lt_of_succ_le hi)).hidden_subset η hη)
      have hwfs : ∀ i, (hi : i ≤ (τ_f :: τs).length) →
          Value.WellFormed D Δ Γwf Αw
            (vl.get ⟨i, by rw [hlen]; omega⟩) true := by
        intro i hi
        induction i with
        | zero =>
            simpa [hfirst] using hwf.1
        | succ i ihIndex =>
            exact Value.WellFormed.subtype_of_le_retarget hD hΓwf hret
              (ihIndex (Nat.le_of_succ_le hi))
              (hsubs i (Nat.lt_of_succ_le hi)) (hHLs i (Nat.le_of_succ_le hi))
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | virtualMutLoan hsource hge hmem hview =>
          injection hsource with heqα₀ heqα heqv heqτ heqτs
          cases heqα₀
          cases heqα
          cases heqv
          cases heqτ
          cases heqτs
          have hsharedMid := SharedSubtypeVT.chain_from_stored_view_retarget hD (by exact hHL)
            hlen hfirst hlast hsubs htos
            (fun i hi _ _ hsharedi =>
              ih i hi (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ'
                Αw hret (hHLs i (Nat.le_of_lt hi)) (hwfs i (Nat.le_of_lt hi)) hsharedi)
            hΓwf hret hwf.1 hmem
            (fun hwfa htoa => by
              have hexact := hwfa.shared_toBC hD
              rw [htoa] at hexact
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
                  Αw hret (hHLs i (Nat.le_of_succ_le hi)) (hwfs i (Nat.le_of_succ_le hi))
                  (ihIndex (Nat.le_of_succ_le hi))
          have hfinal :=
            hsharedChain (τ_f :: τs).length (Nat.le_refl _)
          simpa only [List.get_eq_getElem, hlast] using hfinal
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case fakeMutLoanDeadLeft =>
      intro Α Λ v v' v_inner α hv hdead hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | fakeMutLoan hsource hτ hge hinner =>
          injection hsource
          subst_vars
          exact .mutLoanRight rfl
            (ih (fuel + 1) (Γ'.killOpt _) _ (by
              simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
              omega)
              (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
              (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
              Αw hret hHL hwf
              (hinner.mono (BC.Ctx.Le.kill_self Γ' _)))
      | fakeMutLoanSkip hsource hinner =>
          injection hsource
          subst_vars
          exact ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              hret (.fakeMutLoanDeadLeft rfl hdead hsubInner) hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf
              hret (.fakeMutLoanDeadLeft rfl hdead hsubInner) hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf
              hret (.fakeMutLoanDeadLeft rfl hdead hsubInner) hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case shrLoan =>
      intro Α Λ v v' v_inner v'_inner vis vis' ℓ α β hv hv' hα hguard
        hsubInner ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hα' := hα
      have hguard' := hguard
      /- The payload's well-formedness index is the *source*'s
         (`if vis then insert α Α else Α`), while the sub-derivation runs at the
         *target*'s (`if vis' then insert β Α else Α`). Moving between the
         two is exactly what `Subtype-SharedLoan`'s side condition pays for: at
         `vis' = true` the target's `β` dominates `α` (`hα`), and at
         `vis' = false` `hguard` justifies dropping `α` outright. -/
      have hwfInner :
          v_inner.WellFormed D Δ Γwf (if vis' = true then insert β Αw else Αw)
            true := by
        obtain ⟨-, hwfSrc⟩ := hwf
        cases vis with
        | true =>
            cases vis' with
            | true =>
                refine hwfSrc.relax_alpha (fun γ hγ => ?_) hHL
                rcases Finset.mem_insert.mp hγ with rfl | hγ
                · exact ⟨β, Finset.mem_insert_self _ _, hΓwf.lftLe hα'⟩
                · exact ⟨γ, Finset.mem_insert_of_mem hγ, BC.LftLe.refl⟩
            | false =>
                refine hwfSrc.change_alpha (fun γ hγ => ?_) hHL
                rcases Finset.mem_insert.mp hγ with rfl | hγ
                · rcases hguard' rfl with hdead | ⟨γ₀, hγ₀, hle₀⟩
                  · exact Or.inl (hΓwf.lftDead (hdead.leDead hα'))
                  · rcases hret γ₀ hγ₀ with hd₀ | ⟨δ, hδ, hle₁⟩
                    · exact Or.inl (hd₀.leDead (hΓwf.lftLe (BC.LftLe.trans hα' hle₀)))
                    · exact Or.inr ⟨δ, hδ,
                        BC.LftLe.trans (hΓwf.lftLe (BC.LftLe.trans hα' hle₀)) hle₁⟩
                · exact Or.inr ⟨γ, hγ, BC.LftLe.refl⟩
        | false =>
            cases vis' with
            | true => exact hwfSrc.mono_alpha (Finset.subset_insert _ _)
            | false => exact hwfSrc
      have hretInner : ∀ γ ∈ (if vis' = true then insert β Α else Α),
          BC.LftDead Γwf γ ∨
            ∃ δ ∈ (if vis' = true then insert β Αw else Αw), BC.LftLe Γwf γ δ := by
        intro γ hγ
        cases vis' with
        | true =>
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact Or.inr ⟨_, Finset.mem_insert_self _ _, BC.LftLe.refl⟩
            · rcases hret γ hγ with hd | ⟨δ, hδ, hle⟩
              · exact Or.inl hd
              · exact Or.inr ⟨δ, Finset.mem_insert_of_mem hδ, hle⟩
        | false => exact hret γ hγ
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | shrLoan hsource hτ hinner =>
          injection hsource
          subst_vars
          exact .shrLoan rfl rfl
            (ih (fuel + 1) Γ' _ (by
              simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ' _ hretInner hHL hwfInner hinner)
      | shrLoanLeft hsource hinner =>
          injection hsource
          subst_vars
          exact .shrLoanLeft rfl
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' _ hretInner hHL hwfInner hinner)
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              hret (.shrLoan rfl rfl hα hguard hsubInner) hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf
              hret (.shrLoan rfl rfl hα hguard hsubInner) hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf
              hret (.shrLoan rfl rfl hα hguard hsubInner) hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case shrLoanDeadLeft =>
      intro Α Λ v v' v_inner vis ℓ α hv hdead hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      /- Dropping a shared loan of a dead lifetime moves the payload from
         `insert α Α` back to `Α`; the loan's own deadness is what justifies
         every hidden loan below that was justified by `α`. -/
      have hwfInner : v_inner.WellFormed D Δ Γwf Αw true := by
        obtain ⟨-, hwfSrc⟩ := hwf
        cases vis with
        | false => exact hwfSrc
        | true =>
            refine hwfSrc.change_alpha (fun γ hγ => ?_) hHL
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact Or.inl (hΓwf.lftDead
                (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead))
            · exact Or.inr ⟨γ, hγ, BC.LftLe.refl⟩
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | shrLoan hsource hτ hinner =>
          injection hsource
          subst_vars
          exact .shrLoanRight rfl
            (ih (fuel + 1) Γ' _ (by
              simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ' Αw hret hHL hwfInner hinner)
      | shrLoanLeft hsource hinner =>
          injection hsource
          subst_vars
          exact ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwfInner hinner
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf
              hret (.shrLoanDeadLeft rfl hdead hsubInner) hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf
              hret (.shrLoanDeadLeft rfl hdead hsubInner) hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf
              hret (.shrLoanDeadLeft rfl hdead hsubInner) hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case box =>
      intro Α Λ v v' v_inner v'_inner hv hv' hsubInner ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | box hsource hτ hinner =>
          injection hsource
          subst_vars
          refine .box rfl rfl ?_
          exact ih (fuel + 1) Γ' _ (by
            simp only [BC.Ty.box.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf hret (.box rfl rfl hsubInner) hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf hret (.box rfl rfl hsubInner) hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf hret (.box rfl rfl hsubInner) hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case tuple =>
      intro Α Λ v v' vs vs' hv hv' hlen hsubs
        ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubTuple : Subtype D Δ Γ Α Λ (.tuple vs) (.tuple vs') :=
        .tuple rfl rfl hlen hsubs
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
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
              BC.Ty.getElem_size_lt τs i (by omega)
            omega) hΓΓ'
              hWfΓ'
              Αw hret (fun η hη => hHL η (Values.mem_hidden_of_getElem hiSource hη)) (Values.WellFormed.get hwf i hiSource)
              (hshareds i hiSource)
      | bot hτ hcompat =>
          exact .bot hτ
            (hcompat.subtype_of_le hD hΓwf hret hsubTuple hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf hret hsubTuple hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR
            (hcompat.subtype_of_le hD hΓwf hret hsubTuple hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case bot =>
      intro Α Λ v v' v_inner v'_inner τ_b hv hv' hsubInner
        hforget hcompat ih fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      exact .botEnter rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared)
    case mutBorrowDeadRight =>
      intro Α Λ v v' v'_inner α τ_p τ_c hv' hdead hsubInner hforget hpc hcompat ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v'
      exact .deadMutBorrowEnter rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared)
    case shrBorrowDeadRight =>
      intro Α Λ v v' v'_inner α τ_b hv' hdead hsubInner hforget hcompat ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v'
      exact .deadShrBorrowEnter rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared)
    case botBotEmpty =>
      intro Α Λ v v' τ₀ τ₁ hv hv' hcompat
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.bot none τ₀) (.bot none τ₁) :=
        .botBotEmpty rfl rfl hcompat
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | botBot hsource hτ hview =>
          injection hsource
          subst_vars
          exact .botBot rfl rfl
            (BC.Compat.trans (BC.Compat.symm hcompat) hview)
      | bot hτ hview =>
          exact .bot hτ (hview.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hview =>
          exact .mutBorrowDeadRight hτ hdeadR (hview.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hview =>
          exact .shrBorrowDeadRight hτ hdeadR (hview.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | botEnter hsource _ => simp at hsource
      | deadMutBorrowEnter hsource _ => simp at hsource
      | deadShrBorrowEnter hsource _ => simp at hsource
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case botBotValue =>
      intro Α Λ v v' v_inner w_inner τ₀ τ₁ hv hv' hcompat
        hsubInner hforget hinnerCompat ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubSelf : Subtype D Δ Γ Α Λ
          (.bot (some v_inner) τ₀) (.bot (some w_inner) τ₁) :=
        .botBotValue rfl rfl hcompat hsubInner hforget hinnerCompat
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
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
            (ih (fuel + 1) Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf.2.2.1 hinner)
      | deadMutBorrowEnter hsource _ => simp at hsource
      | deadShrBorrowEnter hsource _ => simp at hsource
      | bot hτ hview =>
          exact .bot hτ (hview.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hview =>
          exact .mutBorrowDeadRight hτ hdeadR (hview.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hview =>
          exact .shrBorrowDeadRight hτ hdeadR (hview.subtype_of_le hD hΓwf hret hsubSelf hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | adt hv _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | variants hv => simp at hv
      | consVariants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case virtualMutLoanRight =>
      intro Α Λ v v' v_inner v'_inner α τ_f τs hv hv'
        hlive hsubInner hforget hbase hseq ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      exact .virtualMutLoanSkip rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared)
    case fakeMutLoanRight =>
      intro Α Λ v v' v_inner v'_inner α hv hv' hsubInner ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      exact .fakeMutLoanSkip rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared)
    case shrLoanRight =>
      intro Α Λ v v' v_inner v'_inner vis ℓ α hv hv' hfresh
        _hvalueFresh hguard hsubInner ih fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hwfInner :
          v_inner.WellFormed D Δ Γwf (if vis = true then insert α Αw else Αw)
            true := by
        cases vis with
        | true => exact hwf.mono_alpha (Finset.subset_insert _ _)
        | false => exact hwf
      have hretInner : ∀ γ ∈ (if vis = true then insert α Α else Α),
          BC.LftDead Γwf γ ∨
            ∃ δ ∈ (if vis = true then insert α Αw else Αw), BC.LftLe Γwf γ δ := by
        intro γ hγ
        cases vis with
        | true =>
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact Or.inr ⟨_, Finset.mem_insert_self _ _, BC.LftLe.refl⟩
            · rcases hret γ hγ with hd | ⟨δ, hδ, hle⟩
              · exact Or.inl hd
              · exact Or.inr ⟨δ, Finset.mem_insert_of_mem hδ, hle⟩
        | false => exact hret γ hγ
      exact .shrLoanLeft rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' _ hretInner hHL hwfInner hshared)
    case adt =>
      intro Α Λ v v' T n cons cons' αs αs' τs τs' vs vs' ηs ζ ζ' φ φ'
        hv hv' hshape hshape' hlenτ hcompatτ hbcsub hη hφ hζ hex hlen hfieldsub hfieldTypes ih
        fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubAdt :
          Subtype D Δ Γ Α Λ
            (.adt T n cons αs τs vs ηs ζ φ)
            (.adt T n cons' αs' τs' vs' ηs ζ' φ') :=
        .adt rfl rfl hshape hshape' hlenτ hcompatτ hbcsub hη hφ hζ hex hlen hfieldsub hfieldTypes
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | adt hsource hτ hd hlenα hlenτV hcompat hm hηS hftEq hlenf hfields =>
          injection hsource with _ hneq hconseq hαseq hτseq hvseq hηseq hζseq hφseq
          subst_vars
          simp only [ite_self]
          /- Metadata compatibility composes across the two layouts without
             imposing a semantic comparison on folded lifetime headers. -/
          refine .adtOld rfl rfl hd hlenα (hlenτ.symm.trans hlenτV)
            (fun j hj => (hcompatτ j (by omega)).symm.trans (hcompat j (by omega)))
            hm hηS rfl (by simp only [BC.TypeDecl.fieldTypes, BC.Constructor.types,
              List.length_map]; omega) (fun k hk hk' => ?_)
          /- The field premise is transported by the `Subtype-Adt` field
             sub-derivation `ih k`, at the *computed* field type
             `(fieldTypes m ᾱ'✝ τ̄'✝)[k]`. This is the recursion that forces the
             lexicographic order: the target is unbounded, so `ih` is used at a
             fresh fuel of its own, which is available precisely because
             `Subtype.rec` runs outside the `fuel` induction. -/
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          have hfk := hfields k hkv
          rw [BC.TypeDecl.subst_field_getElem] at hfk
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ'
            Αw hret (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hkv hη))) (Values.WellFormed.get hwf.adt_values k hkv)
            hfk
      | folded hsource hne hs =>
          /- `SharedSubtype-Folded` reads the pinned initial header `θ₀`, which `Subtype-Adt`
             keeps; an unfolding step reveals no hidden lifetime and no anchor. -/
          injection hsource with hT hn hcons hαs hτs hvs hηs hζs hφs
          subst hcons hαs hζs hηs
          cases cons' with
          | true =>
              obtain ⟨T_d, -, -, -, -, -, -, hnc, -⟩ := hwf
              obtain ⟨-, -, hanc⟩ := hnc rfl
              have hηnil : ηs = [] := by
                by_contra hne'
                exact absurd (hη hne').2 (by decide)
              exact absurd hηnil (hne.elim id hanc)
          | false =>
              obtain ⟨⟨a, θ⟩, rfl⟩ : ∃ h, αs' = some h :=
                Option.ne_none_iff_exists'.mp fun h => absurd (hshape'.mpr h) (by decide)
              obtain ⟨rfl, -⟩ := hbcsub _ _ a θ rfl rfl
              simp only [Bool.false_eq_true, ↓reduceIte] at hζ
              subst hζ
              exact .folded rfl hne hs
      | consVariants hsource hτ hd' hlenτV hcompat hV'' hlk hlenμ hfs hσ hlenm hcm =>
          injection hsource
          subst_vars
          simp only [ite_self]
          refine .consVariants rfl rfl hd' (hlenτ.symm.trans hlenτV)
            (fun j hj => (hcompatτ j (by omega)).symm.trans (hcompat j (by omega)))
            hV'' hlk (hlen.symm.trans hlenμ) (fun k hk => ?_) rfl hlenm hcm
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hkv hη)))
              (Values.WellFormed.get hwf.adt_values k hkv) (hfs k hkv)
      | variants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
      | cons hsource hτ hlenτV hbccompat hlenμ hfieldsv =>
          injection hsource
          subst_vars
          simp only [ite_self]
          rename_i sourceVs μs _
          refine .cons rfl rfl (hlenτ.symm.trans hlenτV) ?_ (hlen.symm.trans hlenμ)
            (fun k hk => ?_)
          · intro j hj
            exact (hcompatτ j (by omega)).symm.trans (hbccompat j (by omega))
          · have hkSource : k < sourceVs.length := by omega
            exact ih k hkSource (fuel + 1) Γ' _ (by
              have hcomponent :=
                BC.Tys.getElem_sizeOf_lt μs k (by omega)
              simp only [BC.Ty.cons.sizeOf_spec] at hsize
              omega) hΓΓ' hWfΓ'
              Αw hret (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hkSource hη))) (Values.WellFormed.get hwf.adt_values k hkSource)
              (hfieldsv k hkSource)
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubAdt hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubAdt hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubAdt hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
    case variants =>
      intro Α Λ v v' T T_d n τs τs' vs vs' V V' σ hv hv' hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀
        hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hfieldsub ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubX : Subtype D Δ Γ Α Λ (.variants T n τs vs V) (.variants T n τs' vs' V') :=
        .variants rfl rfl hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀ hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀
          hcnew₀ hlen hfieldsub
      have hlenτ := hlenτ₀
      have hcompatτ := hτs₀
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | variants hsource hτ hd hlenτV hcompat hV'' hlk hlenμ hfs hσ hlenm hcm =>
          injection hsource
          subst_vars
          refine .variants rfl rfl hd (hlenτ.symm.trans hlenτV)
            (fun j hj => (hcompatτ j (by omega)).symm.trans (hcompat j (by omega)))
            hV'' hlk (hlen.symm.trans hlenμ) (fun k hk => ?_) rfl hlenm hcm
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hkv hη))
              (Values.WellFormed.get hwf.2.2 k hkv) (hfs k hkv)
      | variantsAdt hsource hτ hd hlenα hlenτV hcompat hm hex hσ hlenf hfs =>
          injection hsource
          subst_vars
          refine .variantsAdt rfl rfl hd hlenα (hlenτ.symm.trans hlenτV)
            (fun j hj => (hcompatτ j (by omega)).symm.trans (hcompat j (by omega)))
            hm hex rfl (hlen.symm.trans hlenf) (fun k hk => ?_)
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hkv hη))
              (Values.WellFormed.get hwf.2.2 k hkv) (hfs k hkv)
      | variantsCons hsource hτ hlenτV hcompat hlenμ hfs =>
          injection hsource
          subst_vars
          refine .variantsCons rfl rfl (hlenτ.symm.trans hlenτV)
            (fun j hj => (hcompatτ j (by omega)).symm.trans (hcompat j (by omega)))
            (hlen.symm.trans hlenμ) (fun k hk => ?_)
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hkv hη))
              (Values.WellFormed.get hwf.2.2 k hkv) (hfs k hkv)
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubX hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubX hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubX hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | consVariants hv => simp at hv
    case consVariants =>
      intro Α Λ v v' T T_d n τs vs vs' V hv hv' hd hn hlenV hnone hlen hfieldsub ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubX : Subtype D Δ Γ Α Λ (.adt T n true none τs vs [] none false) (.variants T n τs vs' V) :=
        .consVariants rfl rfl hd hn hlenV hnone hlen hfieldsub
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | adt hsource hτ hd' hlenα hlenτV hcompat hm hex' hσ hlenf hfs =>
          injection hsource
          subst_vars
          refine .variantsAdt rfl rfl hd' hlenα hlenτV hcompat hm hex' rfl (hlen.symm.trans hlenf)
            (fun k hk => ?_)
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hkv hη))
              (Values.WellFormed.get hwf.adt_values k hkv) (hfs k hkv)
      | cons hsource hτ hlenτV hcompat hlenμ hfs =>
          injection hsource
          subst_vars
          refine .variantsCons rfl rfl hlenτV hcompat (hlen.symm.trans hlenμ) (fun k hk => ?_)
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hkv hη))
              (Values.WellFormed.get hwf.adt_values k hkv) (hfs k hkv)
      | consVariants hsource hτ hd' hlenτV hcompat hV'' hlk hlenμ hfs hσ hlenm hcm =>
          injection hsource
          subst_vars
          refine .variants rfl rfl hd' hlenτV hcompat hV'' hlk (hlen.symm.trans hlenμ)
            (fun k hk => ?_) rfl hlenm hcm
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hkv hη))
              (Values.WellFormed.get hwf.adt_values k hkv) (hfs k hkv)
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubX hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubX hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubX hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | variants hv => simp at hv
      | variantsAdt hv => simp at hv
      | variantsCons hv => simp at hv
    case variantsCons =>
      intro Α Λ v v' T T_d n τs vs vs' V hv hv' hd hn hlenV hlen hfieldsub ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubX : Subtype D Δ Γ Α Λ (.variants T n τs vs V) (.adt T n true none τs vs' [] none false) :=
        .variantsCons rfl rfl hd hn hlenV hlen hfieldsub
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | variants hsource hτ hd' hlenτV hcompat hV'' hlk hlenμ hfs hσ hlenm hcm =>
          injection hsource
          subst_vars
          refine .consVariants rfl rfl hd' hlenτV hcompat hV'' hlk (hlen.symm.trans hlenμ)
            (fun k hk => ?_) rfl hlenm hcm
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hkv hη))
              (Values.WellFormed.get hwf.2.2 k hkv) (hfs k hkv)
      | variantsAdt hsource hτ hd' hlenα hlenτV hcompat hm hex hσ hlenf hfs =>
          injection hsource
          subst_vars
          refine .adt rfl rfl hd' hlenα hlenτV hcompat hm hex rfl (hlen.symm.trans hlenf)
            (fun k hk => ?_)
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hkv hη))
              (Values.WellFormed.get hwf.2.2 k hkv) (hfs k hkv)
      | variantsCons hsource hτ hlenτV hcompat hlenμ hfs =>
          injection hsource
          subst_vars
          refine .cons rfl rfl hlenτV hcompat (hlen.symm.trans hlenμ) (fun k hk => ?_)
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hkv hη))
              (Values.WellFormed.get hwf.2.2 k hkv) (hfs k hkv)
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubX hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubX hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubX hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | consVariants hv => simp at hv
    case variantsAdt =>
      intro Α Λ v v' T T_d n τs τs' αs' σ vs vs' V hv hv' hlenτ hcompatτ hlen hfieldsub hd hlenα
        hn hex hσ htyped ih fuel
      induction fuel
      case zero =>
        intro Γ' τ hsize
        omega
      rename_i fuel ihFuel
      intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      subst v'
      have hsubX : Subtype D Δ Γ Α Λ (.variants T n τs vs V) (.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' vs' [] none false) :=
        .variantsAdt rfl rfl hlenτ hcompatτ hlen hfieldsub hd hlenα hn hex hσ htyped
      cases hshared with
      | symbolicElim hv _ _ => simp at hv
      | fnPtr hv _ => simp at hv
      | symbolicSubtype hv _ _ => simp at hv
      | ifThenElseTrue hv _ _ _ => simp at hv
      | ifThenElseFalse hv _ _ _ => simp at hv
      | resLoanDeadRight ht hd hp hf hi =>
          exact .resLoanDeadRight ht hd hp hf
            (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resBorrowRight ht hi =>
          exact .resBorrowRight ht
            (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
      | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
      | activatedResBorrowSkip hv => cases hv
      | var hv hτ hcontains => cases hv
      | variants hsource hτ hd' hlenτV hcompat hV'' hlk hlenμ hfs hσ' hlenm hcm =>
          injection hsource
          subst_vars
          refine .consVariants rfl rfl hd' (hlenτ.symm.trans hlenτV)
            (fun j hj => (hcompatτ j (by omega)).symm.trans (hcompat j (by omega)))
            hV'' hlk (hlen.symm.trans hlenμ) (fun k hk => ?_) rfl hlenm hcm
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hkv hη))
              (Values.WellFormed.get hwf.2.2 k hkv) (hfs k hkv)
      | variantsAdt hsource hτ hd' hlenα' hlenτV hcompat hm hex' hσ' hlenf hfs =>
          injection hsource
          subst_vars
          refine .adt rfl rfl hd' hlenα' (hlenτ.symm.trans hlenτV)
            (fun j hj => (hcompatτ j (by omega)).symm.trans (hcompat j (by omega)))
            hm hex' rfl (hlen.symm.trans hlenf) (fun k hk => ?_)
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hkv hη))
              (Values.WellFormed.get hwf.2.2 k hkv) (hfs k hkv)
      | variantsCons hsource hτ hlenτV hcompat hlenμ hfs =>
          injection hsource
          subst_vars
          refine .cons rfl rfl (hlenτ.symm.trans hlenτV)
            (fun j hj => (hcompatτ j (by omega)).symm.trans (hcompat j (by omega)))
            (hlen.symm.trans hlenμ) (fun k hk => ?_)
          have hkv := Nat.lt_of_lt_of_eq hk hlen.symm
          exact ih k hkv _ Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ' Αw hret
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hkv hη))
              (Values.WellFormed.get hwf.2.2 k hkv) (hfs k hkv)
      | bot hτ hcompat =>
          exact .bot hτ (hcompat.subtype_of_le hD hΓwf hret hsubX hwf hHL)
      | mutBorrowDeadRight hτ hdeadR hcompat =>
          exact .mutBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubX hwf hHL)
      | shrBorrowDeadRight hτ hdeadR hcompat =>
          exact .shrBorrowDeadRight hτ hdeadR (hcompat.subtype_of_le hD hΓwf hret hsubX hwf hHL)
      | mutLoanRight hτ hinner =>
          refine .mutLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.mutLoan.sizeOf_spec] at hsize
            omega)
            (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self Γ' _))
            (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self Γ' _))
            Αw hret hHL hwf hinner
      | shrLoanRight hτ hinner =>
          refine .shrLoanRight hτ ?_
          exact ihFuel _ _ (by
            rw [hτ] at hsize
            simp only [BC.Ty.shrLoan.sizeOf_spec] at hsize
            omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner
      | lit hv _ => simp at hv
      | tuple hv _ _ _ => simp at hv
      | mutBorrow hv _ _ _ _ => simp at hv
      | deadMutBorrow hv _ _ _ _ => simp at hv
      | shrBorrow hv _ _ _ => simp at hv
      | deadShrBorrow hv _ _ _ => simp at hv
      | mutLoan hv _ _ _ => simp at hv
      | virtualMutLoan hv _ _ _ => simp at hv
      | fakeMutLoan hv _ _ _ => simp at hv
      | virtualMutLoanSkip hv _ => simp at hv
      | fakeMutLoanSkip hv _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | box hv _ _ => simp at hv
      | botBot hv _ _ => simp at hv
      | botEnter hv _ => simp at hv
      | deadMutBorrowEnter hv _ => simp at hv
      | deadShrBorrowEnter hv _ => simp at hv
      | shrLoanLeft hv _ => simp at hv
      | cyclicMutLoan hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ _ _ => simp at hv
      | pinnedMutBorrow hv _ _ _ _ => simp at hv
      | folded hv _ _ => simp at hv
      | adt hv _ _ => simp at hv
      | cons hv _ _ _ _ => simp at hv
      | consVariants hv => simp at hv
    case resLoan =>
      intro Α Λ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
        hv hv' ha hb hp hi hpre hs hd hf ht hvis ih fuel
      subst v; subst v'
      have hstep : Subtype D Δ Γ Α Λ
          (.resLoan res ℓ α₀ α p c vis β₀ β f ts)
          (.resLoan res' ℓ α₀ α' p' c' vis' β₀ β' f ts') :=
        .resLoan rfl rfl ha hb hp hi hpre hs hd hf ht hvis
      induction fuel with
      | zero => intro Γ' τ hsize; omega
      | succ fuel ihFuel =>
          intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
          cases hshared with
          | symbolicElim hv _ _ => simp at hv
          | fnPtr hv _ => simp at hv
          | symbolicSubtype hv _ _ => simp at hv
          | ifThenElseTrue hv _ _ _ => simp at hv
          | ifThenElseFalse hv _ _ _ => simp at hv
          | resLoanDeadRight ht hd hp hf hi =>
              exact .resLoanDeadRight ht hd hp hf
                (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
          | resBorrowRight ht hi =>
              exact .resBorrowRight ht
                (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
          | resLoan hv ha₀ hb₀ hp₀ hcurrent hmem hview =>
              cases hv
              have hpwf := (hp.wellFormedL_iff hD).mpr hwf.2.2.2.2.2.2.2.2.2.1.toL
              have hmem' := List.mem_cons.mpr (show _ = f ∨ _ ∈ ts' from
                (List.mem_cons.mp hmem).imp_right (fun hm => hpre.sublist.subset hm))
              exact .resLoan rfl ha₀ hb₀ ((hp.toCompatRec hD hpwf).trans hp₀)
                (ih (sizeOf _ + 1) Γ' _ (Nat.lt_succ_self _) hΓΓ' hWfΓ'
                  _ (BC.LftSet.filterLe_ctxLe_retarget_to hΓwf hret) hHL hwf.2.2.2.1 hcurrent)
                hmem' hview
          | bot hτ hc => exact .bot hτ (hc.subtype_of_le hD hΓwf hret hstep hwf hHL)
          | mutBorrowDeadRight hτ hdeadR hc => exact .mutBorrowDeadRight hτ hdeadR (hc.subtype_of_le hD hΓwf hret hstep hwf hHL)
          | shrBorrowDeadRight hτ hdeadR hc => exact .shrBorrowDeadRight hτ hdeadR (hc.subtype_of_le hD hΓwf hret hstep hwf hHL)
          | mutLoanRight hτ hinner =>
              refine .mutLoanRight hτ ?_
              exact ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega)
                (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self _ _))
                (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self _ _)) Αw hret hHL hwf hinner
          | shrLoanRight hτ hinner =>
              exact .shrLoanRight hτ
                (ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner)
          | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv | deadMutBorrow hv
          | shrBorrow hv | deadShrBorrow hv
          | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
          | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resBorrow hv
          | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
          | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
          | botEnter hv | deadMutBorrowEnter hv | deadShrBorrowEnter hv
          | shrLoanLeft hv | adt hv | folded hv | cons hv | variants hv | consVariants hv
          | variantsAdt hv | variantsCons hv => cases hv
    case resBorrow =>
      intro Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' ha hb hpre hs hf hres fuel
      subst v; subst v'
      have hstep : Subtype D Δ Γ Α Λ
          (.resBorrow res ℓ α₀ α p ts β₀ β f₀ f) (.resBorrow res' ℓ α₀ α' p ts' β₀ β' f₀ f') :=
        .resBorrow rfl rfl ha hb hpre hs hf hres
      induction fuel with
      | zero => intro Γ' τ hsize; omega
      | succ fuel ihFuel =>
          intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
          cases hshared with
          | symbolicElim hv _ _ => simp at hv
          | fnPtr hv _ => simp at hv
          | symbolicSubtype hv _ _ => simp at hv
          | ifThenElseTrue hv _ _ _ => simp at hv
          | ifThenElseFalse hv _ _ _ => simp at hv
          | resLoanDeadRight ht hd hp hf hi =>
              exact .resLoanDeadRight ht hd hp hf
                (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
          | resBorrowRight ht hi =>
              exact .resBorrowRight ht
                (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
          | resBorrow hv ha₀ hb₀ hmem hc hview =>
              cases hv
              have hmem' := List.mem_cons.mpr (show _ = p ∨ _ ∈ ts' from
                (List.mem_cons.mp hmem).imp_right (fun hm => hpre.sublist.subset hm))
              exact .resBorrow rfl ha₀ hb₀ hmem' hc hview
          | bot hτ hc => exact .bot hτ (hc.subtype_of_le hD hΓwf hret hstep hwf hHL)
          | mutBorrowDeadRight hτ hdeadR hc => exact .mutBorrowDeadRight hτ hdeadR (hc.subtype_of_le hD hΓwf hret hstep hwf hHL)
          | shrBorrowDeadRight hτ hdeadR hc => exact .shrBorrowDeadRight hτ hdeadR (hc.subtype_of_le hD hΓwf hret hstep hwf hHL)
          | mutLoanRight hτ hinner =>
              refine .mutLoanRight hτ ?_
              exact ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega)
                (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self _ _))
                (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self _ _)) Αw hret hHL hwf hinner
          | shrLoanRight hτ hinner =>
              exact .shrLoanRight hτ
                (ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner)
          | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv | deadMutBorrow hv
          | shrBorrow hv | deadShrBorrow hv
          | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
          | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resLoan hv
          | cyclicResLoan hv | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
          | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
          | botEnter hv | deadMutBorrowEnter hv | deadShrBorrowEnter hv
          | shrLoanLeft hv | adt hv | folded hv | cons hv | variants hv | consVariants hv
          | variantsAdt hv | variantsCons hv => cases hv
    case cyclicResLoan =>
      intro Α Λ v v' c vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hb hpre hs hd fuel
      subst v; subst v'
      have hstep : Subtype D Δ Γ Α Λ
          (.cyclicResLoan vis ℓ Α_c β₀ β f ts c) (.cyclicResLoan vis' ℓ Α_c β₀ β' f ts' c) :=
        .cyclicResLoan rfl rfl hb hpre hs hd
      induction fuel with
      | zero => intro Γ' τ hsize; omega
      | succ fuel ihFuel =>
          intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
          cases hshared with
          | symbolicElim hv _ _ => simp at hv
          | fnPtr hv _ => simp at hv
          | symbolicSubtype hv _ _ => simp at hv
          | ifThenElseTrue hv _ _ _ => simp at hv
          | ifThenElseFalse hv _ _ _ => simp at hv
          | resLoanDeadRight ht hd hp hf hi =>
              exact .resLoanDeadRight ht hd hp hf
                (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
          | resBorrowRight ht hi =>
              exact .resBorrowRight ht
                (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
          | cyclicResLoan hv hb₀ hmem hview =>
              cases hv
              have hmem' := List.mem_cons.mpr (show _ = f ∨ _ ∈ ts' from
                (List.mem_cons.mp hmem).imp_right (fun hm => hpre.sublist.subset hm))
              exact .cyclicResLoan rfl hb₀ hmem' hview
          | bot hτ hc => exact .bot hτ (hc.subtype_of_le hD hΓwf hret hstep hwf hHL)
          | mutBorrowDeadRight hτ hdeadR hc => exact .mutBorrowDeadRight hτ hdeadR (hc.subtype_of_le hD hΓwf hret hstep hwf hHL)
          | shrBorrowDeadRight hτ hdeadR hc => exact .shrBorrowDeadRight hτ hdeadR (hc.subtype_of_le hD hΓwf hret hstep hwf hHL)
          | mutLoanRight hτ hinner =>
              refine .mutLoanRight hτ ?_
              exact ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega)
                (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self _ _))
                (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self _ _)) Αw hret hHL hwf hinner
          | shrLoanRight hτ hinner =>
              exact .shrLoanRight hτ
                (ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner)
          | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv | deadMutBorrow hv
          | shrBorrow hv | deadShrBorrow hv
          | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
          | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resLoan hv | resBorrow hv
          | cyclicResBorrow hv | activatedResLoan hv | activatedResBorrow hv
          | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
          | botEnter hv | deadMutBorrowEnter hv | deadShrBorrowEnter hv
          | shrLoanLeft hv | adt hv | folded hv | cons hv | variants hv | consVariants hv
          | variantsAdt hv | variantsCons hv => cases hv
    case cyclicResBorrow =>
      intro Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts' hv hv' hb hpre hf hs fuel
      subst v; subst v'
      have hstep : Subtype D Δ Γ Α Λ
          (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) (.cyclicResBorrow ℓ Α_c β₀ β' f₀ f' p ts') :=
        .cyclicResBorrow rfl rfl hb hpre hf hs
      induction fuel with
      | zero => intro Γ' τ hsize; omega
      | succ fuel ihFuel =>
          intro Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
          cases hshared with
          | symbolicElim hv _ _ => simp at hv
          | fnPtr hv _ => simp at hv
          | symbolicSubtype hv _ _ => simp at hv
          | ifThenElseTrue hv _ _ _ => simp at hv
          | ifThenElseFalse hv _ _ _ => simp at hv
          | resLoanDeadRight ht hd hp hf hi =>
              exact .resLoanDeadRight ht hd hp hf
                (ihFuel _ _ (by have hlt := resLoanRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
          | resBorrowRight ht hi =>
              exact .resBorrowRight ht
                (ihFuel _ _ (by have hlt := resBorrowRight_rank ht; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hi)
          | cyclicResBorrow hv hτ hb₀ hmem hc hview =>
              cases hv
              have hmem' := List.mem_cons.mpr (show _ = p ∨ _ ∈ ts' from
                (List.mem_cons.mp hmem).imp_right (fun hm => hpre.sublist.subset hm))
              exact .cyclicResBorrow rfl hτ hb₀ hmem' hc hview
          | bot hτ hc => exact .bot hτ (hc.subtype_of_le hD hΓwf hret hstep hwf hHL)
          | mutBorrowDeadRight hτ hdeadR hc => exact .mutBorrowDeadRight hτ hdeadR (hc.subtype_of_le hD hΓwf hret hstep hwf hHL)
          | shrBorrowDeadRight hτ hdeadR hc => exact .shrBorrowDeadRight hτ hdeadR (hc.subtype_of_le hD hΓwf hret hstep hwf hHL)
          | mutLoanRight hτ hinner =>
              refine .mutLoanRight hτ ?_
              exact ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega)
                (BC.Ctx.Le.trans hΓΓ' (BC.Ctx.Le.kill_self _ _))
                (BC.Ctx.Le.trans hWfΓ' (BC.Ctx.Le.kill_self _ _)) Αw hret hHL hwf hinner
          | shrLoanRight hτ hinner =>
              exact .shrLoanRight hτ
                (ihFuel _ _ (by rw [hτ] at hsize; simp at hsize; omega) hΓΓ' hWfΓ' Αw hret hHL hwf hinner)
          | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv | deadMutBorrow hv
          | shrBorrow hv | deadShrBorrow hv
          | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
          | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | resLoan hv | resBorrow hv
          | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv
          | activatedResLoanSkip hv | activatedResBorrowSkip hv | box hv | botBot hv
          | botEnter hv | deadMutBorrowEnter hv | deadShrBorrowEnter hv
          | shrLoanLeft hv | adt hv | folded hv | cons hv | variants hv | consVariants hv
          | variantsAdt hv | variantsCons hv => cases hv
    case activatedResLoanRight =>
      intro Α Λ v v' α β p c f hv hd hpc hcf ht fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v'
      exact .activatedResLoanSkip rfl hshared
    case activatedResBorrowRight =>
      intro Α Λ v v' α β p f hv ht fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v'
      exact .activatedResBorrowSkip rfl hshared
    case activatedResLoan =>
      intro Α Λ v v' l l' α α' β β' p p' c c' f f' hv hv' hs hd hi ht ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v; subst v'
      have hpayload := hshared.activatedLoan_payload_aux hD rfl hwf
      exact .activatedResLoanSkip rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf.2.2.1 hpayload)
    case activatedResBorrow =>
      intro Α Λ v v' b b' α α' β β' p p' f f' hv hv' hs hi ht ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v; subst v'
      have hpayload := hshared.activatedBorrow_payload_aux hD rfl hwf
      exact .activatedResBorrowSkip rfl
        (ih fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf.2.1 hpayload)
    case activatedResLoanLeft =>
      intro Α Λ v v' l α β p c f hv hf hd hi ht ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      exact ih fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf.2.2.1
        (hshared.activatedLoan_payload_aux hD rfl hwf)
    case activatedResBorrowLeft =>
      intro Α Λ v v' b α β p f hv hd hi ht ih
        fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf hshared
      subst v
      exact ih fuel Γ' τ hsize hΓΓ' hWfΓ' Αw hret hHL hwf.2.1
        (hshared.activatedBorrow_payload_aux hD rfl hwf)
  exact key hΓwf hsub (sizeOf τ + 1) Γ' τ (by omega) hΓΓ' hWfΓ' Αw hret hHL hwf hshared

/-- Shared views are preserved by a subtyping step of a well-formed value. -/
theorem SharedSubtypeVT.subtype {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hshared : SharedSubtypeVT D Δ Γ v τ)
    (hsub : Subtype D Δ Γ Α Λ v v')
    (hHL : v.HiddenLive Γ) :
    SharedSubtypeVT D Δ Γ v' τ :=
  SharedSubtypeVT.subtype_structural hD
    (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ)
    (fun β hβ => Or.inr ⟨β, hβ, BC.LftLe.refl⟩) hwf.to_allowDead hshared hsub hHL

theorem SharedSubtypeVT.subtype_of_le {Δ : TyVarCtx} {Γ Γ' Γwf : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : v.WellFormed D Δ Γwf Α allowDead)
    (hshared : SharedSubtypeVT D Δ Γ' v τ)
    (hsub : Subtype D Δ Γ Α Λ v v')
    (hHL : v.HiddenLive Γwf) :
    SharedSubtypeVT D Δ Γ' v' τ :=
  SharedSubtypeVT.subtype_structural hD
    hΓΓ' hΓwf hWfΓ' (fun β hβ => Or.inr ⟨β, hβ, BC.LftLe.refl⟩)
    hwf.to_allowDead hshared hsub hHL

/-- `SharedSubtypeVT.subtype_of_le` with the value well formed at a set `Αw`
    that covers the subtyping set `Α`. -/
theorem SharedSubtypeVT.subtype_of_le_retarget {Δ : TyVarCtx} {Γ Γ' Γwf : LftCtx}
    {Α Αw : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hret : ∀ β ∈ Α, BC.LftDead Γwf β ∨ ∃ γ ∈ Αw, BC.LftLe Γwf β γ)
    (hwf : v.WellFormed D Δ Γwf Αw allowDead)
    (hshared : SharedSubtypeVT D Δ Γ' v τ)
    (hsub : Subtype D Δ Γ Α Λ v v')
    (hHL : v.HiddenLive Γwf) :
    SharedSubtypeVT D Δ Γ' v' τ :=
  SharedSubtypeVT.subtype_structural hD
    hΓΓ' hΓwf hWfΓ' hret hwf.to_allowDead hshared hsub hHL
end BorrowCheck.LLBCA

end

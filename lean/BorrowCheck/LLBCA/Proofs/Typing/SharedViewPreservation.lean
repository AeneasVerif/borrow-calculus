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

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeMono
public import BorrowCheck.LLBCA.Proofs.Typing.SharedToBCB
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype
public import BorrowCheck.BC.Proofs.ExtModes
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenDistinct

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

theorem resLoanRight_rank {τ p c f : BC.Value} {α β : Option BC.LftVar}
    (ht : τ = .resLoan α p c β f) :
    sizeOf (BC.Value.mutLoan β f) < sizeOf τ := by
  subst ht
  cases α with
  | none => simp; omega
  | some α => simp; omega

theorem resBorrowRight_rank {τ p f : BC.Value} {α β : Option BC.LftVar}
    (ht : τ = .resBorrow α p β f) :
    sizeOf (BC.Value.mutBorrow β f p) < sizeOf τ := by
  subst ht
  cases α with
  | none => simp; omega
  | some α => simp; omega

/-- `resLoanRight_rank` for coerced lifetimes, stated with `BC.LftVar.ofOpt` (the
    form `decreasing_by` normalizes the coerced lifetimes to). -/
theorem resLoanRight_rank_ofOpt {τ p c f : BC.Value} {α β : Option Lifetime}
    (ht : τ = .resLoan (α >>= fun a => pure (BC.LftVar.free a)) p c
      (β >>= fun a => pure (BC.LftVar.free a)) f) :
    sizeOf (BC.Value.mutLoan (BC.LftVar.ofOpt β) f) < sizeOf τ := by
  simpa only [BC.LftVar.monadLift_eq_ofOpt] using resLoanRight_rank ht

/-- `resBorrowRight_rank` for coerced lifetimes (see `resLoanRight_rank_ofOpt`). -/
theorem resBorrowRight_rank_ofOpt {τ p f : BC.Value} {α β : Option Lifetime}
    (ht : τ = .resBorrow (α >>= fun a => pure (BC.LftVar.free a)) p
      (β >>= fun a => pure (BC.LftVar.free a)) f) :
    sizeOf (BC.Value.mutBorrow (BC.LftVar.ofOpt β) f p) < sizeOf τ := by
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


/-- The hypothesis of the view transports (`Value.SatBelowMode`) holds along a chain of
    subtyping steps from its first value (subtyping records no new hidden constraint). -/
theorem Value.SatBelowMode.chain {Δ : TyVarCtx} {Γ : BC.LftCtx} {Γ' : LftCtx}
    {H : Finset Lifetime} {m : BC.ExtSubtypeMode} {Α : BC.LftSet} {Λ : Finset LoanId}
    {views : List BC.Value} {vl : List Value} {v₀ : Value}
    (hlen : vl.length = views.length + 1)
    (hfirst : vl[0] = v₀)
    (hsubs : ∀ i, (hi : i < views.length) →
      Subtype D Δ (.ext Γ) Α (accumulatedLoanSet Λ vl i)
        (vl.get ⟨i, by rw [hlen]; omega⟩)
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩))
    (hsat : Value.SatBelowMode Γ' H m v₀) :
    ∀ i, (hi : i ≤ views.length) →
      Value.SatBelowMode Γ' H m (vl.get ⟨i, by rw [hlen]; omega⟩) := by
  intro i hi
  induction i with
  | zero => simpa [hfirst] using hsat
  | succ i ih => exact (ih (Nat.le_of_succ_le hi)).subtype (hsubs i (Nat.lt_of_succ_le hi))

/-- The hypothesis of the view transports holds along a chain of subtyping steps when it
    holds for its last value (subtyping keeps the recorded hidden constraints exactly). -/
theorem Value.SatBelowMode.chain_rev {Δ : TyVarCtx} {Γ : BC.LftCtx} {Γ' : LftCtx}
    {H : Finset Lifetime} {m : BC.ExtSubtypeMode} {Α : BC.LftSet} {Λ : Finset LoanId}
    {views : List BC.Value} {vl : List Value} {v_f : Value}
    (hlen : vl.length = views.length + 1)
    (hlast : vl[views.length] = v_f)
    (hsubs : ∀ i, (hi : i < views.length) →
      Subtype D Δ (.ext Γ) Α (accumulatedLoanSet Λ vl i)
        (vl.get ⟨i, by rw [hlen]; omega⟩)
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩))
    (hsat : Value.SatBelowMode Γ' H m v_f) :
    ∀ i, (hi : i ≤ views.length) →
      Value.SatBelowMode Γ' H m (vl.get ⟨i, by rw [hlen]; omega⟩) := by
  have key : ∀ k i, (hi : i ≤ views.length) → i + k = views.length →
      Value.SatBelowMode Γ' H m (vl.get ⟨i, by rw [hlen]; omega⟩) := by
    intro k
    induction k with
    | zero =>
        intro i hi hk
        have hi' : i = views.length := by omega
        subst hi'
        simpa [hlast] using hsat
    | succ k ih =>
        intro i hi hk
        exact (ih (i + 1) (by omega) (by omega)).subtype_rev (hsubs i (by omega))
  intro i hi
  exact key (views.length - i) i hi (by omega)

/-- `SharedSubtypeVT.chain_from_stored_view_retarget`, the anchor also knowing that the
    anchored chain value records (`shared_hidden_constraints`, in every mode and at the view
    context) no constraint that the first one does not (subtyping records no new one). -/
theorem SharedSubtypeVT.chain_from_stored_view_retarget_hid {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ : BC.LftCtx} {Γ' Γwf : LftCtx} {m : BC.ExtSubtypeMode}
    {Α Αw : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {views : List BC.Value}
    {vl : List Value} {v₀ v_f : Value}
    {τ_view τ : BC.Value}
    (hlen : vl.length = views.length + 1)
    (hfirst : vl[0] = v₀)
    (hlast : vl[views.length] = v_f)
    (hsubs : ∀ i, (hi : i < views.length) →
      Subtype D Δ (.ext Γ) Α (accumulatedLoanSet Λ vl i)
        (vl.get ⟨i, by rw [hlen]; omega⟩)
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩))
    (htos : ∀ i, (hi : i < views.length) →
      (vl.get ⟨i + 1, by rw [hlen]; omega⟩).toBC =
        views.get ⟨i, hi⟩)
    (hsteps : ∀ {ad : Bool} (i : Nat), (hi : i < views.length) →
      Value.WellFormed D Δ Γwf Αw
        (vl.get ⟨i, by rw [hlen]; omega⟩) ad →
      SharedSubtypeVT D Δ Γ' m
        (vl.get ⟨i, by rw [hlen]; omega⟩) τ →
      SharedSubtypeVT D Δ Γ' m
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩) τ)
    (hΓwf : BC.Ctx.Le Γ Γwf) (hwfΓ : BC.Ctx.Le Γwf Γ)
    (hret : ∀ β ∈ Α, BC.LftDead Γwf β ∨ β ∈ Αw)
    (hwf₀ : v₀.WellFormed D Δ Γwf Αw allowDead)
    (hmem : τ_view ∈ views)
    (hanchor : ∀ {w : Value} {ad : Bool}, w.WellFormed D Δ Γwf Αw ad →
      w.toBC = τ_view →
      (∀ m', Value.sharedHiddenConstraints Γ' m' w ⊆ Value.sharedHiddenConstraints Γ' m' v₀) →
      SharedSubtypeVT D Δ Γ' m w τ) :
    SharedSubtypeVT D Δ Γ' m v_f τ := by
  have hwfs : ∀ i, (hi : i ≤ views.length) →
      Value.WellFormed D Δ Γwf Αw
        (vl.get ⟨i, by rw [hlen]; omega⟩) true := by
    intro i hi
    induction i with
    | zero =>
        simpa [hfirst] using hwf₀.to_allowDead
    | succ i ih =>
        exact Value.WellFormed.subtype_of_le_retarget hD hΓwf hwfΓ hret
          (ih (Nat.le_of_succ_le hi))
          (hsubs i (Nat.lt_of_succ_le hi))
  have hhid : ∀ i, (hi : i ≤ views.length) → ∀ m',
      Value.sharedHiddenConstraints Γ' m' (vl.get ⟨i, by rw [hlen]; omega⟩) ⊆
        Value.sharedHiddenConstraints Γ' m' v₀ := by
    intro i hi
    induction i with
    | zero => intro m'; simp [hfirst]
    | succ i ih =>
        intro m'
        exact ((hsubs i (Nat.lt_of_succ_le hi)).sharedHiddenConstraints_subset Γ' m').trans
          (ih (Nat.le_of_succ_le hi) m')
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  have hto := htos j hj
  have hviewEq : views[j] = τ_view := hget
  have htoView :
      (vl.get ⟨j + 1, by rw [hlen]; omega⟩).toBC = τ_view := by
    simpa only [List.get_eq_getElem, hviewEq] using hto
  have hanchor : SharedSubtypeVT D Δ Γ' m
      (vl.get ⟨j + 1, by rw [hlen]; omega⟩) τ :=
    hanchor (hwfs (j + 1) (by omega)) htoView (hhid (j + 1) (by omega))
  have hafter : ∀ k, (hjk : j + 1 ≤ k) →
      (hk : k ≤ views.length) →
      SharedSubtypeVT D Δ Γ' m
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

theorem SharedSubtypeVT.chain_from_stored_view_retarget {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ : BC.LftCtx} {Γ' Γwf : LftCtx} {m : BC.ExtSubtypeMode}
    {Α Αw : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {views : List BC.Value}
    {vl : List Value} {v₀ v_f : Value}
    {τ_view τ : BC.Value}
    (hlen : vl.length = views.length + 1)
    (hfirst : vl[0] = v₀)
    (hlast : vl[views.length] = v_f)
    (hsubs : ∀ i, (hi : i < views.length) →
      Subtype D Δ (.ext Γ) Α (accumulatedLoanSet Λ vl i)
        (vl.get ⟨i, by rw [hlen]; omega⟩)
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩))
    (htos : ∀ i, (hi : i < views.length) →
      (vl.get ⟨i + 1, by rw [hlen]; omega⟩).toBC =
        views.get ⟨i, hi⟩)
    (hsteps : ∀ {ad : Bool} (i : Nat), (hi : i < views.length) →
      Value.WellFormed D Δ Γwf Αw
        (vl.get ⟨i, by rw [hlen]; omega⟩) ad →
      SharedSubtypeVT D Δ Γ' m
        (vl.get ⟨i, by rw [hlen]; omega⟩) τ →
      SharedSubtypeVT D Δ Γ' m
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩) τ)
    (hΓwf : BC.Ctx.Le Γ Γwf) (hwfΓ : BC.Ctx.Le Γwf Γ)
    (hret : ∀ β ∈ Α, BC.LftDead Γwf β ∨ β ∈ Αw)
    (hwf₀ : v₀.WellFormed D Δ Γwf Αw allowDead)
    (hmem : τ_view ∈ views)
    (hanchor : ∀ {w : Value} {ad : Bool}, w.WellFormed D Δ Γwf Αw ad →
      w.toBC = τ_view → SharedSubtypeVT D Δ Γ' m w τ) :
    SharedSubtypeVT D Δ Γ' m v_f τ :=
  SharedSubtypeVT.chain_from_stored_view_retarget_hid hD hlen hfirst hlast hsubs htos hsteps
    hΓwf hwfΓ hret hwf₀ hmem (fun hwf hto _ => hanchor hwf hto)

/-- `SharedSubtypeVT.chain_from_stored_view_retarget` with `Αw = Α`. -/
theorem SharedSubtypeVT.chain_from_stored_view {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ : BC.LftCtx} {Γ' Γwf : LftCtx} {m : BC.ExtSubtypeMode}
    {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {views : List BC.Value}
    {vl : List Value} {v₀ v_f : Value}
    {τ_view τ : BC.Value}
    (hlen : vl.length = views.length + 1)
    (hfirst : vl[0] = v₀)
    (hlast : vl[views.length] = v_f)
    (hsubs : ∀ i, (hi : i < views.length) →
      Subtype D Δ (.ext Γ) Α (accumulatedLoanSet Λ vl i)
        (vl.get ⟨i, by rw [hlen]; omega⟩)
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩))
    (htos : ∀ i, (hi : i < views.length) →
      (vl.get ⟨i + 1, by rw [hlen]; omega⟩).toBC =
        views.get ⟨i, hi⟩)
    (hsteps : ∀ {ad : Bool} (i : Nat), (hi : i < views.length) →
      Value.WellFormed D Δ Γwf Α
        (vl.get ⟨i, by rw [hlen]; omega⟩) ad →
      SharedSubtypeVT D Δ Γ' m
        (vl.get ⟨i, by rw [hlen]; omega⟩) τ →
      SharedSubtypeVT D Δ Γ' m
        (vl.get ⟨i + 1, by rw [hlen]; omega⟩) τ)
    (hΓwf : BC.Ctx.Le Γ Γwf) (hwfΓ : BC.Ctx.Le Γwf Γ)
    (hwf₀ : v₀.WellFormed D Δ Γwf Α allowDead)
    (hmem : τ_view ∈ views)
    (hanchor : ∀ {w : Value} {ad : Bool}, w.WellFormed D Δ Γwf Α ad →
      w.toBC = τ_view → SharedSubtypeVT D Δ Γ' m w τ) :
    SharedSubtypeVT D Δ Γ' m v_f τ :=
  SharedSubtypeVT.chain_from_stored_view_retarget hD hlen hfirst hlast hsubs htos
    hsteps hΓwf hwfΓ (fun _ hβ => Or.inr hβ) hwf₀ hmem hanchor
/-- `CompatType.subtype` specialised to the shape used throughout the
    structural lemma below: the target's well-formedness and the source's
    deep constructor-indexing are both derivable from the source's. -/
private theorem CompatType.subtype_of_le {Δ : TyVarCtx} {Γ : BC.LftCtx} {Γwf : LftCtx}
    {Α Αw : BC.LftSet} {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΓwf : BC.Ctx.Le Γ Γwf) (hwfΓ : BC.Ctx.Le Γwf Γ)
    (hret : ∀ β ∈ Α, BC.LftDead Γwf β ∨ β ∈ Αw)
    {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hsub : Subtype D Δ (.ext Γ) Α Λ v v')
    (hwf : v.WellFormed D Δ Γwf Αw true) :
    CompatType D v' τ :=
  hcompat.subtype hD hsub hwf
    (Value.WellFormed.subtype_of_le_retarget hD hΓwf hwfΓ hret hwf hsub)

private theorem activatedLoan_payload_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {ad : Bool} {α β : Option Lifetime}
    {p c f : BC.Value} {v : Value} {ηs : List Lifetime}
    (hD : D.WellFormed)
    (hw : (Value.activatedResLoan α p c β f v ηs).WellFormed D Δ Γ Α ad) :
    BC.Compat D v.toBC (Value.activatedResLoan α p c β f v ηs).toBC := by
  have hr := BC.Value.WellFormedL.resLoan_iff.mp hw.2.1.toL
  apply BC.Compat.ofShapeRec hw.2.2.1.toBC hw.toBC (hw.2.2.1.weak hD).toBC_closed
    (hw.weak hD).toBC_closed
  have he := hw.2.2.2.toShape
  simp only [BC.Value.shape] at he
  simpa only [Value.toBC, BC.Value.shape] using
    he.trans (hr.1.symm.trans hr.2.1).toShape.symm

private theorem activatedBorrow_payload_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {ad : Bool} {α β : Option Lifetime}
    {p f : BC.Value} {v : Value}
    (hD : D.WellFormed)
    (hw : (Value.activatedResBorrow α p β f v).WellFormed D Δ Γ Α ad) :
    BC.Compat D v.toBC (Value.activatedResBorrow α p β f v).toBC := by
  apply BC.Compat.ofShapeRec hw.2.1.toBC hw.toBC (hw.2.1.weak hD).toBC_closed
    (hw.weak hD).toBC_closed
  simpa only [Value.toBC, BC.Value.shape] using hw.2.2.toShape

/- The loan payload eliminator uses generic reserved-right directly. The
   borrow eliminator remains conditional at live reservation lifetimes. -/
private theorem SharedSubtypeVT.activatedLoan_payload_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {source : Value} {τ : BC.Value}
    (hD : D.WellFormed) (h : SharedSubtypeVT D Δ Γ m source τ) :
    ∀ {α β : Option Lifetime} {p c f : BC.Value} {v : Value} {ηs : List Lifetime}
      {Γwf : LftCtx} {Α : BC.LftSet} {ad : Bool},
      source = .activatedResLoan α p c β f v ηs →
      source.WellFormed D Δ Γwf Α ad → SharedSubtypeVT D Δ Γ m v τ := by
  induction h with
  | activatedResLoan hv ht hd hp hc hi ih =>
      intro α β p c f v ηs Γwf Α ad he hw
      subst hv
      cases he
      have ho := SharedSubtypeVT.wellFormedWF hD hw (.activatedResLoan rfl ht hd hp hc hi)
      subst ht
      obtain ⟨hpc, hpf, -⟩ := BC.Value.WellFormed.resLoan_iff.mp ho
      exact .resLoanDeadRight rfl hd hpc (hpc.symm.trans hpf) hi
  | activatedResLoanSkip hv hi ih =>
      intro α β p c f v ηs Γwf Α ad he hw
      subst hv
      cases he
      exact hi
  | ghost hv hi ih =>
      intro α β p c f v ηs Γwf Α ad he hw
      subst hv
      cases he
  | resLoanDeadRight ht hd hpc hcf hi ih =>
      intro α β p c f v ηs Γwf Α ad he hw
      exact .resLoanDeadRight ht hd hpc hcf (ih he hw)
  | resBorrowRight ht hi ih =>
      intro α β p c f v ηs Γwf Α ad he hw
      exact .resBorrowRight ht (ih he hw)
  | mutLoanRight ht hi ih =>
      intro α β p c f v ηs Γwf Α ad he hw
      exact .mutLoanRight ht (ih he hw)
  | shrLoanRight ht hi ih =>
      intro α β p c f v ηs Γwf Α ad he hw
      exact .shrLoanRight ht (ih he hw)
  | mutLoanRightExists ht hm hi hs ih =>
      intro α β p c f v ηs Γwf Α ad he hw
      exact .mutLoanRightExists ht hm (ih he hw) hs
  | resBorrowRightExists ht hm hi hs ih =>
      intro α β p c f v ηs Γwf Α ad he hw
      exact .resBorrowRightExists ht hm (ih he hw) hs
  | lower hm hle hi ih =>
      intro α β p c f v ηs Γwf Α ad he hw
      exact .lower hm hle (ih he hw)
  | bot ht hc =>
      intro α β p c f v ηs Γwf Α ad he hw
      rw [he] at hc hw
      exact .bot ht ((activatedLoan_payload_compat hD hw).trans hc)
  | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | mutBorrowExists hv | cyclicMutBorrowExists hv | deadMutBorrowExists hv | mutLoanExists hv
  | virtualMutLoanExists hv | fakeMutLoanExists hv | resBorrowExists hv
  | cyclicResBorrowExists hv | resLoanExists hv | cyclicResLoanExists hv | adtView hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | box hv | adt hv | cons hv
  | botBot hv | botEnter hv | shrLoanLeft hv | symbolicElim hv | symbolicSubtype hv
  | ifThenElseTrue hv | ifThenElseFalse hv | fnPtr hv =>
      intro α β p c f v ηs Γwf Α ad he hw
      rw [hv] at he
      cases he

private theorem SharedSubtypeVT.activatedBorrow_payload_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {source : Value} {τ : BC.Value}
    (hD : D.WellFormed) (h : SharedSubtypeVT D Δ Γ m source τ) :
    ∀ {α β : Option Lifetime} {p f : BC.Value} {v : Value}
      {Γwf : LftCtx} {Α : BC.LftSet} {ad : Bool},
      source = .activatedResBorrow α p β f v →
      source.WellFormed D Δ Γwf Α ad → SharedSubtypeVT D Δ Γ m v τ := by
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
  | mutLoanRightExists ht hm hi hs ih =>
      intro α β p f v Γwf Α ad he hw
      exact .mutLoanRightExists ht hm (ih he hw) hs
  | resBorrowRightExists ht hm hi hs ih =>
      intro α β p f v Γwf Α ad he hw
      exact .resBorrowRightExists ht hm (ih he hw) hs
  | lower hm hle hi ih =>
      intro α β p f v Γwf Α ad he hw
      exact .lower hm hle (ih he hw)
  | bot ht hc =>
      intro α β p f v Γwf Α ad he hw
      rw [he] at hc hw
      exact .bot ht ((activatedBorrow_payload_compat hD hw).trans hc)
  | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | mutBorrowExists hv | cyclicMutBorrowExists hv | deadMutBorrowExists hv | mutLoanExists hv
  | virtualMutLoanExists hv | fakeMutLoanExists hv | resBorrowExists hv
  | cyclicResBorrowExists hv | resLoanExists hv | cyclicResLoanExists hv | adtView hv
  | activatedResLoan hv | activatedResLoanSkip hv | ghost hv | box hv | adt hv | cons hv
  | botBot hv | botEnter hv | shrLoanLeft hv | symbolicElim hv | symbolicSubtype hv
  | ifThenElseTrue hv | ifThenElseFalse hv | fnPtr hv =>
      intro α β p f v Γwf Α ad he hw
      rw [hv] at he
      cases he

/-- Shared typing by a rule directed by the value (all rules except the
    target-wrapping ones SharedSubtype-ReservedLoan-Dead-Right, -ReservedBorrow-Right,
    -Bot, -MutableLoan-Right, -SharedLoan-Right and -MutableLoan-Right-Exists), with the
    value as an index (proof-side auxiliary for `SharedSubtypeVT.subtype_structural`):
    case analysis on a value of known shape only produces the rules for that shape. -/
private inductive VTC :
    BC.DeclCtx → TyVarCtx → LftCtx → BC.ExtSubtypeMode → Value → BC.Value → Prop where
  | lit : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {τ : BC.Value}
      {transparent : Bool} {lit : BC.Literal.Val} {τ_lit : BC.Literal.Ty},
      τ = .lit τ_lit →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.lit (.val lit)) (.lit τ_lit) →
      VTC D Δ Γ m (.lit none ⟨transparent, lit⟩) τ
  | var : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {τ : BC.Value} {name : String} {v_inner : Value},
      τ = .var name →
      Δ.Contains name →
      VTC D Δ Γ m (.var name v_inner) τ
  | mutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {τ : BC.Value}
      {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ'_p τ'_c : BC.Value} {v_c : Value},
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ (some α₀) β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      SharedSubtypeVT D Δ Γ m.strict v_c τ'_c →
      VTC D Δ Γ m (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) τ
  | mutBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {ρ : Option Lifetime} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {γ β : Option Lifetime} {τ_p_0 τ_p τ''_p τ''_c τ'_p τ'_c : BC.Value} {v_c : Value},
      τ = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ (some α₀) γ →
      LftGe Γ (some α₀) β →
      BC.Compat D τ_p_0 τ''_p →
      SharedSubtypeVT D Δ Γ (BC.ExtSubtypeMode.cross Γ m γ) v_c τ''_c →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutBorrow γ τ''_p τ''_c) (.mutBorrow β τ'_p τ'_c) →
      VTC D Δ Γ m (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) τ
  | cyclicMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value},
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      Pin D Δ (.ext Γ) ∅ m.strict τ_c_0 τ'_c →
      VTC D Δ Γ m (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) τ
  | cyclicMutBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value} {ρ : Option Lifetime}
      {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value} {v_c : Value},
      τ = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ α β →
      BC.Compat D τ_p_0 τ'_p →
      Pin D Δ (.ext Γ) ∅ m
        (.mutBorrow α τ_p_0 τ_c_0) (.mutBorrow β τ'_p τ'_c) →
      VTC D Δ Γ m (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) τ
  | deadMutBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value}
      {ηs : List Lifetime},
      τ = .mutBorrow β τ'_p τ'_c →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_p τ_p_0 →
      Pin D Δ (.ext Γ) ∅ m.strict τ_c_0 τ'_c →
      VTC D Δ Γ m (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) τ
  | deadMutBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value} {ρ : Option Lifetime}
      {α : Option Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c : BC.Value}
      {ηs : List Lifetime},
      τ = .mutBorrow β τ'_p τ'_c →
      m = .sharedExists ρ →
      LftGe Γ α β →
      BC.Compat D τ_p_0 τ'_p →
      Pin D Δ (.ext Γ) ∅ m
        (.mutBorrow α τ_p_0 τ_c_0) (.mutBorrow β τ'_p τ'_c) →
      VTC D Δ Γ m (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) τ
  | shrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {τ_b τ' : BC.Value},
      τ = .shrBorrow β τ' →
      LftGe Γ (some α₀) β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow (some α₀) τ₀) (.shrBorrow β τ') →
      VTC D Δ Γ m (.shrBorrow ℓ α₀ τ₀ α τ_b) τ
  | deadShrBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {τ₀ τ_b τ' : BC.Value},
      τ = .shrBorrow β τ' →
      LftGe Γ α β →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.shrBorrow α τ₀) (.shrBorrow β τ') →
      VTC D Δ Γ m (.deadShrBorrow α τ₀ τ_b) τ
  | mutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      VTC D Δ Γ m (.mutLoan vis ℓ α₀ α τ_f τ_seq) τ
  | mutLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value} {ρ : Option Lifetime}
      {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      VTC D Δ Γ m (.mutLoan vis ℓ α₀ α τ_f τ_seq) τ
  | virtualMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      LftLe Γ (some α₀) β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      VTC D Δ Γ m (.virtualMutLoan α₀ α v_inner τ_f τ_seq) τ
  | virtualMutLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value} {ρ : Option Lifetime}
      {α₀ α : Lifetime} {β : Option Lifetime} {v_inner : Value}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      τ_view ∈ τ_f :: τ_seq →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      VTC D Δ Γ m (.virtualMutLoan α₀ α v_inner τ_f τ_seq) τ
  | cyclicMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {β : Option Lifetime}
      {τ_f τ_view : BC.Value} {τ_seq : List BC.Value},
      τ_view ∈ τ_f :: τ_seq →
      Pin D Δ (.ext Γ) ∅ m (.mutLoan β τ_view) τ →
      VTC D Δ Γ m (.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq) τ
  | fakeMutLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      τ = .mutLoan β τ' →
      LftLe Γ α β →
      SharedSubtypeVT D Δ Γ m.strict v_inner τ' →
      VTC D Δ Γ m (.fakeMutLoan α v_inner) τ
  | fakeMutLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value} {ρ : Option Lifetime}
      {α : Option Lifetime} {β : Option Lifetime} {v_inner : Value} {τ' : BC.Value},
      τ = .mutLoan β τ' →
      m = .sharedExists ρ →
      LftLe Γ ρ β →
      SharedSubtypeVT D Δ Γ .sharedStrict v_inner τ' →
      VTC D Δ Γ m (.fakeMutLoan α v_inner) τ
  | virtualMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {α₀ α : Lifetime} {v_inner : Value}
      {τ_f : BC.Value} {τ_seq : List BC.Value},
      SharedSubtypeVT D Δ Γ m v_inner τ →
      VTC D Δ Γ m (.virtualMutLoan α₀ α v_inner τ_f τ_seq) τ
  | fakeMutLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {α : Option Lifetime} {v_inner : Value},
      SharedSubtypeVT D Δ Γ m v_inner τ →
      VTC D Δ Γ m (.fakeMutLoan α v_inner) τ
  | shrLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {β : Option Lifetime}
      {v_inner : Value}
      {τ' : BC.Value},
      τ = .shrLoan β τ' →
      SharedSubtypeVT D Δ Γ m v_inner τ' →
      VTC D Δ Γ m (.shrLoan vis ℓ α v_inner) τ
  | resBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode}
      {τ τ_p τ_f_0 τ_f τ'_f τ_view : BC.Value} {τs : List BC.Value}
      {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      LftLe Γ (some α₀) α' → LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_f τ_f_0 →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resBorrow α' τ_view β' τ'_f) τ →
      VTC D Δ Γ m (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) τ
  | resBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {ρ : Option Lifetime}
      {τ τ_p τ_f_0 τ_f τ'_f τ_view : BC.Value} {τs : List BC.Value}
      {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      m = .sharedExists ρ →
      LftLe Γ ρ α' → LftGe Γ (some β₀) β' →
      τ_view ∈ τ_p :: τs →
      BC.Compat D τ_f_0 τ'_f →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resBorrow α' τ_view β' τ'_f) τ →
      VTC D Δ Γ m (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) τ
  | cyclicResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value}
      {τs : List BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {β' : Option Lifetime},
      τ = .mutBorrow β' τ'_f τ'_c →
      LftGe Γ (some β₀) β' → τ_view ∈ τ_p :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ'_f τ_f_0 →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_view τ'_c →
      VTC D Δ Γ m (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) τ
  | cyclicResBorrowExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {ρ : Option Lifetime}
      {τ τ_f_0 τ_f τ'_f τ_p τ'_c τ_view : BC.Value}
      {τs : List BC.Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {β' : Option Lifetime},
      τ = .mutBorrow β' τ'_f τ'_c →
      m = .sharedExists ρ →
      LftGe Γ (some β₀) β' → τ_view ∈ τ_p :: τs →
      BC.Compat D τ_f_0 τ'_f →
      Pin D Δ (.ext Γ) ∅ m
        (.mutBorrow (some β₀) τ_f_0 τ_view) (.mutBorrow β' τ'_f τ'_c) →
      VTC D Δ Γ m (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) τ
  | activatedResBorrow : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v_b : Value} {τ τ_p τ'_p τ_f τ'_f : BC.Value}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      τ = .resBorrow α' τ'_p β' τ'_f →
      SharedSubtypeVT D Δ Γ m v_b (.mutBorrow β' τ'_f τ'_p) →
      VTC D Δ Γ m (.activatedResBorrow α τ_p β τ_f v_b) τ
  | activatedResBorrowSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v_b : Value} {τ τ_p τ_f : BC.Value} {α β : Option Lifetime},
      SharedSubtypeVT D Δ Γ m v_b τ → VTC D Δ Γ m (.activatedResBorrow α τ_p β τ_f v_b) τ
  | resLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v_c : Value}
      {τ τ_p τ'_p τ'_c τ_f τ_view : BC.Value} {τs : List BC.Value}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime},
      LftGe Γ (some α₀) α' → LftLe Γ (some β₀) β' →
      BC.Compat D τ_p τ'_p →
      SharedSubtypeVT D Δ Γ m.strict v_c τ'_c →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resLoan α' τ'_p τ'_c β' τ_view) τ →
      VTC D Δ Γ m (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) τ
  | resLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v_c : Value} {ρ : Option Lifetime}
      {τ τ_p τ'_p τ'_c τ_f τ_view : BC.Value} {τs : List BC.Value}
      {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime} {μ : Option Lifetime},
      m = .sharedExists ρ → LftLe Γ ρ μ →
      LftGe Γ (some α₀) α' → LftLe Γ ρ β' →
      BC.Compat D τ_p τ'_p →
      SharedSubtypeVT D Δ Γ (BC.ExtSubtypeMode.cross Γ (.sharedExists μ) α') v_c τ'_c →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resLoan α' τ'_p τ'_c β' τ_view) τ →
      VTC D Δ Γ m (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) τ
  | cyclicResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v_c : Value} {τ τ_f τ_view : BC.Value} {τs : List BC.Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β' : Option Lifetime},
      LftLe Γ (some β₀) β' → τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β' τ_view) τ →
      VTC D Δ Γ m (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) τ
  | cyclicResLoanExists : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v_c : Value} {ρ : Option Lifetime}
      {τ τ_f τ_view : BC.Value} {τs : List BC.Value}
      {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β' : Option Lifetime},
      m = .sharedExists ρ →
      LftLe Γ ρ β' → τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β' τ_view) τ →
      VTC D Δ Γ m (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) τ
  | activatedResLoan : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v_l : Value} {τ τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value}
      {α : Option Lifetime} {α' : Option Lifetime}
      {β : Option Lifetime} {β' : Option Lifetime} {ηs : List Lifetime},
      τ = .resLoan α' τ'_p τ'_c β' τ'_f →
      LftDead Γ α' →
      BC.Compat D τ_p τ'_p →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_c τ'_c →
      SharedSubtypeVT D Δ Γ m v_l (.mutLoan β' τ'_f) →
      VTC D Δ Γ m (.activatedResLoan α τ_p τ_c β τ_f v_l ηs) τ
  | activatedResLoanSkip : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v_l : Value} {τ τ_p τ_c τ_f : BC.Value} {α β : Option Lifetime}
      {ηs : List Lifetime},
      SharedSubtypeVT D Δ Γ m v_l τ → VTC D Δ Γ m (.activatedResLoan α τ_p τ_c β τ_f v_l ηs) τ
  | ghost : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {v₀ : Value} {τ : BC.Value} {ηs : List Lifetime},
      SharedSubtypeVT D Δ Γ m v₀ τ → VTC D Δ Γ m (.ghost v₀ ηs) τ
  | box : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {v_inner : Value} {τ' : BC.Value},
      τ = .box τ' →
      SharedSubtypeVT D Δ Γ m v_inner τ' →
      VTC D Δ Γ m (.box v_inner) τ
  | tuple : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {vs : List Value} {τs : List BC.Value},
      τ = .tuple τs →
      (hlen : vs.length = τs.length) →
      (∀ i (hi : i < vs.length),
        SharedSubtypeVT D Δ Γ m vs[i] τs[i]) →
      VTC D Δ Γ m (.tuple vs) τ
  | fnPtr : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ' : BC.Value}
      {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
      {n : Nat} {C' : List BC.LftVarConstraint} {τs' : List BC.Value} {τ'_out : BC.Value},
      τ' = .fnPtr n C' τs' τ'_out →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ_fn_0 τ' →
      VTC D Δ Γ m (.fnPtr f τs τ_fn τ_fn_0) τ'
  | botBot : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {v_inner : Option Value} {τ₀ τ_b : BC.Value},
      τ = .bot τ_b →
      BC.Compat D τ₀ τ_b →
      VTC D Δ Γ m (.bot v_inner τ₀) τ
  | botEnter : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {v_inner : Value} {τ₀ : BC.Value},
      SharedSubtypeVT D Δ Γ m v_inner τ →
      VTC D Δ Γ m (.bot (some v_inner) τ₀) τ
  | shrLoanLeft : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
      {m : BC.ExtSubtypeMode} {τ : BC.Value}
      {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v_inner : Value},
      SharedSubtypeVT D Δ Γ m v_inner τ →
      VTC D Δ Γ m (.shrLoan vis ℓ α v_inner) τ
  | adt : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {τ : BC.Value} {T : String} {T_d : BC.TypeDecl} {n : Nat}
      {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
      {αs' : List (Option Lifetime)} {τs' τf : List BC.Value}
      {vs : List Value} {ηs : List Lifetime},
      τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hn : n < T_d.constructors.length) →
      ηs.length = (T_d.ctorExists n).length →
      (∀ ρ, m = .sharedExists ρ → ∀ l (hl : l < ηs.length), LftGe Γ (some ηs[l]) ρ) →
      T_d.fieldTypes n αs' τs' (ηs.map some) = τf →
      (hlen : vs.length = τf.length) →
      (∀ k (hk : k < vs.length) (hk' : k < τf.length),
        SharedSubtypeVT D Δ Γ m vs[k] τf[k]) →
      VTC D Δ Γ m (.adt T n cons αs? τs vs ηs) τ
  | adtView : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {τ : BC.Value} {ρ : Option Lifetime} {T : String} {T_d : BC.TypeDecl}
      {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
      {αs' : List (Option Lifetime)} {τs' τf : List BC.Value}
      {vs : List Value} {ηs : List Lifetime},
      τ = .adt T (αs'.map BC.LftVar.ofOpt) τs' →
      m = .sharedExists ρ →
      D.HasTypeDecl T T_d →
      αs'.length = T_d.lifetimes.length →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hn : n < T_d.constructors.length) →
      T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ) = τf →
      (hlen : vs.length = τf.length) →
      (∀ k (hk : k < vs.length) (hk' : k < τf.length),
        SharedSubtypeVT D Δ Γ m vs[k] τf[k]) →
      VTC D Δ Γ m (.adt T n cons αs? τs vs ηs) τ
  | cons : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {τ : BC.Value} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
      {vs : List Value} {ηs : List Lifetime} {μs : List BC.Value},
      τ = .cons T n τs' μs →
      (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (hlen : vs.length = μs.length) →
      (∀ k (hk : k < vs.length), SharedSubtypeVT D Δ Γ m vs[k] μs[k]) →
      VTC D Δ Γ m (.adt T n cons αs? τs vs ηs) τ
  | symbolicElim : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {τ : BC.Value} {s : SymbolId} {vis : Bool}
      {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      τ = .lit τ_lit →
      SharedSubtypeVT D Δ Γ m (.lit none v_lit) (.lit τ_lit) →
      VTC D Δ Γ m (.lit (some (s, vis)) v_lit) τ
  | symbolicSubtype : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {τ : BC.Value} {s : SymbolId} {vis : Bool}
      {v_lit : Literal} {τ_lit : BC.Literal.Ty},
      τ = .symbolic s τ_lit →
      SharedSubtypeVT D Δ Γ m (.lit none v_lit) (.lit τ_lit) →
      VTC D Δ Γ m (.lit (some (s, vis)) v_lit) τ
  | ifThenElseTrue : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
      target = .ifThenElse s τ'₀ τ'₁ →
      SharedSubtypeVT D Δ Γ m v τ'₀ →
      Pin D Δ (.ext Γ) ∅ m τ_i_0 τ'₁ →
      VTC D Δ Γ m (.ifThenElse s true v τ_i_0 τ) target
  | ifThenElseFalse : ∀ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
      {v : Value} {target τ_i_0 τ τ'₀ τ'₁ : BC.Value} {s : SymbolId},
      target = .ifThenElse s τ'₀ τ'₁ →
      Pin D Δ (.ext Γ) ∅ m τ_i_0 τ'₀ →
      SharedSubtypeVT D Δ Γ m v τ'₁ →
      VTC D Δ Γ m (.ifThenElse s false v τ_i_0 τ) target

/-- Lowering the dead lifetime of a mutable borrow type, as a step in `ext(Γ)` of a shared
    mode `shared-exists(ρ^?)`. -/
private theorem deadLower_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ρ α β : Option Lifetime} {τ_p τ_c : BC.Value} (hdead : BC.LftDead Γ.toLftCtx α) :
    BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ)
      (.mutBorrow β τ_p τ_c) (.mutBorrow α τ_p τ_c) :=
  .mutBorrowExists rfl rfl rfl (.deadLe hdead)
    ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
    (BC.Compat.refl rfl) (BC.ExtSubtype.refl_ext _)

/-- The pinned initial views of a dead or cyclic mutable borrow form a well-formed
    mutable-borrow type, at any lifetime. -/
theorem pinnedMB_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed)
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} (hpc : BC.Compat D τ_p τ_c)
    (hwfP : BC.Value.WellFormed D Δ.toBC τ_p)
    (hsub : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ_p τ_p_0)
    (hshr : Pin D Δ (.ext Γ) ∅ .sharedStrict τ_c_0 τ_c)
    (hwfC₀ : BC.Value.WellFormed D Δ.toBC τ_c_0) :
    BC.Value.WellFormed D Δ.toBC (.mutBorrow β τ_p_0 τ_c_0) :=
  BC.Value.WellFormed.mutBorrow_iff.mpr ⟨((hsub.wf_compat hD hwfP).symm.trans hpc).trans
    (hshr.wf_compat hD hwfC₀).symm, hsub.wf_fwd hD hwfP, hwfC₀, by
      rcases β with _ | b
      · simp [BC.LftVar.ClosedIn]
      · simp [BC.LftVar.ClosedIn]⟩

private theorem VTC.toVT {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} (h : VTC D Δ Γ m v τ) :
    SharedSubtypeVT D Δ Γ m v τ := by
  cases h with
  | lit h0 h1 => exact .lit rfl h0 h1
  | var h0 h1 => exact .var rfl h0 h1
  | mutBorrow h0 h1 h2 h3 => exact .mutBorrow rfl h0 h1 h2 h3
  | mutBorrowExists h0 h1 h2 h3 h4 h5 h6 => exact .mutBorrowExists rfl h0 h1 h2 h3 h4 h5 h6
  | cyclicMutBorrow h0 h1 h2 h3 => exact .cyclicMutBorrow rfl h0 h1 h2 h3
  | cyclicMutBorrowExists h0 h1 h2 h3 h4 => exact .cyclicMutBorrowExists rfl h0 h1 h2 h3 h4
  | deadMutBorrow h0 h1 h2 h3 => exact .deadMutBorrow rfl h0 h1 h2 h3
  | deadMutBorrowExists h0 h1 h2 h3 h4 => exact .deadMutBorrowExists rfl h0 h1 h2 h3 h4
  | shrBorrow h0 h1 h2 => exact .shrBorrow rfl h0 h1 h2
  | deadShrBorrow h0 h1 h2 => exact .deadShrBorrow rfl h0 h1 h2
  | mutLoan h0 h1 h2 => exact .mutLoan rfl h0 h1 h2
  | mutLoanExists h0 h1 h2 h3 => exact .mutLoanExists rfl h0 h1 h2 h3
  | virtualMutLoan h0 h1 h2 => exact .virtualMutLoan rfl h0 h1 h2
  | virtualMutLoanExists h0 h1 h2 h3 => exact .virtualMutLoanExists rfl h0 h1 h2 h3
  | cyclicMutLoan h0 h1 => exact .cyclicMutLoan rfl h0 h1
  | fakeMutLoan h0 h1 h2 => exact .fakeMutLoan rfl h0 h1 h2
  | fakeMutLoanExists h0 h1 h2 h3 => exact .fakeMutLoanExists rfl h0 h1 h2 h3
  | virtualMutLoanSkip h0 => exact .virtualMutLoanSkip rfl h0
  | fakeMutLoanSkip h0 => exact .fakeMutLoanSkip rfl h0
  | shrLoan h0 h1 => exact .shrLoan rfl h0 h1
  | resBorrow h0 h1 h2 h3 h4 => exact .resBorrow rfl h0 h1 h2 h3 h4
  | resBorrowExists h0 h1 h2 h3 h4 h5 => exact .resBorrowExists rfl h0 h1 h2 h3 h4 h5
  | cyclicResBorrow h0 h1 h2 h3 h4 => exact .cyclicResBorrow rfl h0 h1 h2 h3 h4
  | cyclicResBorrowExists h0 h1 h2 h3 h4 h5 => exact .cyclicResBorrowExists rfl h0 h1 h2 h3 h4 h5
  | activatedResBorrow h0 h1 => exact .activatedResBorrow rfl h0 h1
  | activatedResBorrowSkip h0 => exact .activatedResBorrowSkip rfl h0
  | resLoan h0 h1 h2 h3 h4 h5 => exact .resLoan rfl h0 h1 h2 h3 h4 h5
  | resLoanExists h0 h1 h2 h3 h4 h5 h6 h7 => exact .resLoanExists rfl h0 h1 h2 h3 h4 h5 h6 h7
  | cyclicResLoan h0 h1 h2 => exact .cyclicResLoan rfl h0 h1 h2
  | cyclicResLoanExists h0 h1 h2 h3 => exact .cyclicResLoanExists rfl h0 h1 h2 h3
  | activatedResLoan h0 h1 h2 h3 h4 => exact .activatedResLoan rfl h0 h1 h2 h3 h4
  | activatedResLoanSkip h0 => exact .activatedResLoanSkip rfl h0
  | ghost h0 => exact .ghost rfl h0
  | box h0 h1 => exact .box rfl h0 h1
  | tuple h0 h1 h2 => exact .tuple rfl h0 h1 h2
  | fnPtr h0 h1 => exact .fnPtr rfl h0 h1
  | botBot h0 h1 => exact .botBot rfl h0 h1
  | botEnter h0 => exact .botEnter rfl h0
  | shrLoanLeft h0 => exact .shrLoanLeft rfl h0
  | adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .adt rfl h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .adtView rfl h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  | cons h0 h1 h2 h3 h4 => exact .cons rfl h0 h1 h2 h3 h4
  | symbolicElim h0 h1 => exact .symbolicElim rfl h0 h1
  | symbolicSubtype h0 h1 => exact .symbolicSubtype rfl h0 h1
  | ifThenElseTrue h0 h1 h2 => exact .ifThenElseTrue rfl h0 h1 h2
  | ifThenElseFalse h0 h1 h2 => exact .ifThenElseFalse rfl h0 h1 h2

/-- A statement about the shared typings of `v` that holds for the value-directed
    rules (`VTC`) holds for every shared typing of `v`: the target-wrapping rules
    commute with it, `SharedSubtype-Bot` given the compatibility transfer `hbot`. -/
private theorem SharedSubtypeVT.wrapLift {D : BC.DeclCtx} {Δ : TyVarCtx} {v v' : Value}
    {P : LftCtx → BC.ExtSubtypeMode → Prop}
    (hP : ∀ Γ' m α, P Γ' m → P (Γ'.kill α) .sharedStrict)
    (hbot : ∀ {τ_b : BC.Value}, CompatType D v τ_b → CompatType D v' τ_b)
    (hcore : ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, P Γ' m → m.IsShared →
      VTC D Δ Γ' m v τ → SharedSubtypeVT D Δ Γ' m v' τ)
    {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value} (hΓ' : P Γ' m) (hm : m.IsShared)
    (h : SharedSubtypeVT D Δ Γ' m v τ) : SharedSubtypeVT D Δ Γ' m v' τ := by
  induction h with
  | resLoanDeadRight ht hd hp hf hi ih => exact .resLoanDeadRight ht hd hp hf (ih hbot hcore hΓ' hm)
  | resBorrowRight ht hi ih => exact .resBorrowRight ht (ih hbot hcore hΓ' hm)
  | bot ht hc => exact .bot ht (hbot hc)
  | mutLoanRight ht hi ih =>
      exact .mutLoanRight ht (ih hbot hcore (hP _ _ _ hΓ') BC.ExtSubtypeMode.isShared_sharedStrict)
  | shrLoanRight ht hi ih => exact .shrLoanRight ht (ih hbot hcore hΓ' hm)
  | mutLoanRightExists ht hmρ hi hs ih => exact .mutLoanRightExists ht hmρ (ih hbot hcore hΓ' hm) hs
  | resBorrowRightExists ht hmρ hi hs ih => exact .resBorrowRightExists ht hmρ (ih hbot hcore hΓ' hm) hs
  | lower hmρ hle hi ih =>
      -- TODO(exadt-w3): SharedSubtype-Lower case: the IH needs `P Γ' (shared-exists(ρ))` for the longer `ρ`, while only `P Γ' (shared-exists(ρ'))` is known (`P` is not assumed monotone in the mode).
      sorry
  | lit hv h0 h1 =>
      subst hv
      exact hcore hΓ' hm (.lit h0 h1)
  | var hv h0 h1 =>
      subst hv
      exact hcore hΓ' hm (.var h0 h1)
  | mutBorrow hv h0 h1 h2 h3 _ =>
      subst hv
      exact hcore hΓ' hm (.mutBorrow h0 h1 h2 h3)
  | mutBorrowExists hv h0 h1 h2 h3 h4 h5 h6 _ =>
      subst hv
      exact hcore hΓ' hm (.mutBorrowExists h0 h1 h2 h3 h4 h5 h6)
  | cyclicMutBorrow hv h0 h1 h2 h3 =>
      subst hv
      exact hcore hΓ' hm (.cyclicMutBorrow h0 h1 h2 h3)
  | cyclicMutBorrowExists hv h0 h1 h2 h3 h4 =>
      subst hv
      exact hcore hΓ' hm (.cyclicMutBorrowExists h0 h1 h2 h3 h4)
  | deadMutBorrow hv h0 h1 h2 h3 =>
      subst hv
      exact hcore hΓ' hm (.deadMutBorrow h0 h1 h2 h3)
  | deadMutBorrowExists hv h0 h1 h2 h3 h4 =>
      subst hv
      exact hcore hΓ' hm (.deadMutBorrowExists h0 h1 h2 h3 h4)
  | shrBorrow hv h0 h1 h2 =>
      subst hv
      exact hcore hΓ' hm (.shrBorrow h0 h1 h2)
  | deadShrBorrow hv h0 h1 h2 =>
      subst hv
      exact hcore hΓ' hm (.deadShrBorrow h0 h1 h2)
  | mutLoan hv h0 h1 h2 =>
      subst hv
      exact hcore hΓ' hm (.mutLoan h0 h1 h2)
  | mutLoanExists hv h0 h1 h2 h3 =>
      subst hv
      exact hcore hΓ' hm (.mutLoanExists h0 h1 h2 h3)
  | virtualMutLoan hv h0 h1 h2 =>
      subst hv
      exact hcore hΓ' hm (.virtualMutLoan h0 h1 h2)
  | virtualMutLoanExists hv h0 h1 h2 h3 =>
      subst hv
      exact hcore hΓ' hm (.virtualMutLoanExists h0 h1 h2 h3)
  | cyclicMutLoan hv h0 h1 =>
      subst hv
      exact hcore hΓ' hm (.cyclicMutLoan h0 h1)
  | fakeMutLoan hv h0 h1 h2 _ =>
      subst hv
      exact hcore hΓ' hm (.fakeMutLoan h0 h1 h2)
  | fakeMutLoanExists hv h0 h1 h2 h3 _ =>
      subst hv
      exact hcore hΓ' hm (.fakeMutLoanExists h0 h1 h2 h3)
  | virtualMutLoanSkip hv h0 _ =>
      subst hv
      exact hcore hΓ' hm (.virtualMutLoanSkip h0)
  | fakeMutLoanSkip hv h0 _ =>
      subst hv
      exact hcore hΓ' hm (.fakeMutLoanSkip h0)
  | shrLoan hv h0 h1 _ =>
      subst hv
      exact hcore hΓ' hm (.shrLoan h0 h1)
  | resBorrow hv h0 h1 h2 h3 h4 =>
      subst hv
      exact hcore hΓ' hm (.resBorrow h0 h1 h2 h3 h4)
  | resBorrowExists hv h0 h1 h2 h3 h4 h5 =>
      subst hv
      exact hcore hΓ' hm (.resBorrowExists h0 h1 h2 h3 h4 h5)
  | cyclicResBorrow hv h0 h1 h2 h3 h4 =>
      subst hv
      exact hcore hΓ' hm (.cyclicResBorrow h0 h1 h2 h3 h4)
  | cyclicResBorrowExists hv h0 h1 h2 h3 h4 h5 =>
      subst hv
      exact hcore hΓ' hm (.cyclicResBorrowExists h0 h1 h2 h3 h4 h5)
  | activatedResBorrow hv h0 h1 _ =>
      subst hv
      exact hcore hΓ' hm (.activatedResBorrow h0 h1)
  | activatedResBorrowSkip hv h0 _ =>
      subst hv
      exact hcore hΓ' hm (.activatedResBorrowSkip h0)
  | resLoan hv h0 h1 h2 h3 h4 h5 _ =>
      subst hv
      exact hcore hΓ' hm (.resLoan h0 h1 h2 h3 h4 h5)
  | resLoanExists hv h0 h1 h2 h3 h4 h5 h6 h7 _ =>
      subst hv
      exact hcore hΓ' hm (.resLoanExists h0 h1 h2 h3 h4 h5 h6 h7)
  | cyclicResLoan hv h0 h1 h2 =>
      subst hv
      exact hcore hΓ' hm (.cyclicResLoan h0 h1 h2)
  | cyclicResLoanExists hv h0 h1 h2 h3 =>
      subst hv
      exact hcore hΓ' hm (.cyclicResLoanExists h0 h1 h2 h3)
  | activatedResLoan hv h0 h1 h2 h3 h4 _ =>
      subst hv
      exact hcore hΓ' hm (.activatedResLoan h0 h1 h2 h3 h4)
  | activatedResLoanSkip hv h0 _ =>
      subst hv
      exact hcore hΓ' hm (.activatedResLoanSkip h0)
  | ghost hv h0 _ =>
      subst hv
      exact hcore hΓ' hm (.ghost h0)
  | box hv h0 h1 _ =>
      subst hv
      exact hcore hΓ' hm (.box h0 h1)
  | tuple hv h0 h1 h2 _ =>
      subst hv
      exact hcore hΓ' hm (.tuple h0 h1 h2)
  | fnPtr hv h0 h1 =>
      subst hv
      exact hcore hΓ' hm (.fnPtr h0 h1)
  | botBot hv h0 h1 =>
      subst hv
      exact hcore hΓ' hm (.botBot h0 h1)
  | botEnter hv h0 _ =>
      subst hv
      exact hcore hΓ' hm (.botEnter h0)
  | shrLoanLeft hv h0 _ =>
      subst hv
      exact hcore hΓ' hm (.shrLoanLeft h0)
  | adt hv h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ =>
      subst hv
      exact hcore hΓ' hm (.adt h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
  | adtView hv h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 _ =>
      subst hv
      exact hcore hΓ' hm (.adtView h0 h1 h2 h3 h4 h5 h6 h7 h8 h9)
  | cons hv h0 h1 h2 h3 h4 _ =>
      subst hv
      exact hcore hΓ' hm (.cons h0 h1 h2 h3 h4)
  | symbolicElim hv h0 h1 _ =>
      subst hv
      exact hcore hΓ' hm (.symbolicElim h0 h1)
  | symbolicSubtype hv h0 h1 _ =>
      subst hv
      exact hcore hΓ' hm (.symbolicSubtype h0 h1)
  | ifThenElseTrue hv h0 h1 h2 _ =>
      subst hv
      exact hcore hΓ' hm (.ifThenElseTrue h0 h1 h2)
  | ifThenElseFalse hv h0 h1 h2 _ =>
      subst hv
      exact hcore hΓ' hm (.ifThenElseFalse h0 h1 h2)

private theorem SharedSubtypeVT.subtype_structural {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Γ' Γwf : LftCtx} {m : BC.ExtSubtypeMode}
    {Α Αw : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hm : m.IsShared)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf) (hwfΓ : BC.Ctx.Le Γwf Γ)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hret : ∀ β ∈ Α, BC.LftDead Γwf β ∨ β ∈ Αw)
    (hwf : v.WellFormed D Δ Γwf Αw true)
    (hsat : Value.SatBelowMode Γ' ∅ m v)
    (hshared : SharedSubtypeVT D Δ Γ' m v τ)
    (hsub : Subtype D Δ (.ext Γ) Α Λ v v') :
    SharedSubtypeVT D Δ Γ' m v' τ := by
  /- `Subtype.rec` runs outermost; each case only treats the value-directed shared
     typing rules (`VTC`) of its source value, the target-wrapping rules being
     commuted by `SharedSubtypeVT.wrapLift` (`lift`). The view context `Γ'` weakens
     both the derivation context `Γ` and the well-formedness context `Γwf`. -/
  have hPkill : ∀ (Γ'' : LftCtx) (α : Option Lifetime),
      (BC.Ctx.Le Γ Γ'' ∧ BC.Ctx.Le Γwf Γ'') →
      (BC.Ctx.Le Γ (Γ''.kill α) ∧ BC.Ctx.Le Γwf (Γ''.kill α)) := by
    intro Γ'' α h
    have hk : BC.Ctx.Le Γ''.toLftCtx (Γ''.kill α).toLftCtx := by
      rw [LftCtx.kill_toLftCtx]
      exact BC.Ctx.Le.kill_self _ _
    exact ⟨h.1.trans hk, h.2.trans hk⟩
  have lift : ∀ {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
      (t : Subtype D Δ (.ext Γ) Α Λ v v') (Αw : BC.LftSet),
      (∀ β ∈ Α, BC.LftDead Γwf β ∨ β ∈ Αw) →
      v.WellFormed D Δ Γwf Αw true →
      (∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value},
        BC.Ctx.Le Γ Γ' ∧ BC.Ctx.Le Γwf Γ' → Value.SatBelowMode Γ' ∅ m v → m.IsShared →
        VTC D Δ Γ' m v τ → SharedSubtypeVT D Δ Γ' m v' τ) →
      ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value},
        BC.Ctx.Le Γ Γ' ∧ BC.Ctx.Le Γwf Γ' → Value.SatBelowMode Γ' ∅ m v → m.IsShared →
        SharedSubtypeVT D Δ Γ' m v τ → SharedSubtypeVT D Δ Γ' m v' τ :=
    by
      intro Α Λ v v' t Αw hret hwf hcore Γ' m τ hP hH hm h
      exact SharedSubtypeVT.wrapLift
        (P := fun Γ'' m'' => (BC.Ctx.Le Γ Γ'' ∧ BC.Ctx.Le Γwf Γ'') ∧ Value.SatBelowMode Γ'' ∅ m'' v)
        (fun Γ'' _ α h => ⟨hPkill Γ'' α h.1, Value.SatBelowMode.sharedStrict⟩)
        (fun hc => hc.subtype_of_le hD hΓwf hwfΓ hret t hwf)
        (fun hPH hm' hc => hcore hPH.1 hPH.2 hm' hc) ⟨hP, hH⟩ hm h
  have key : ∀ {Γx : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value},
      Subtype D Δ Γx Α Λ v v' → Γx = .ext Γ →
      ∀ Αw : BC.LftSet, (∀ β ∈ Α, BC.LftDead Γwf β ∨ β ∈ Αw) →
      v.WellFormed D Δ Γwf Αw true →
      ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' ∧ BC.Ctx.Le Γwf Γ' → Value.SatBelowMode Γ' ∅ m v → m.IsShared →
      VTC D Δ Γ' m v τ → SharedSubtypeVT D Δ Γ' m v' τ := by
    intro Γx Α Λ v v' hsub
    apply Subtype.rec (t := hsub)
      (motive := fun Α _ v v' _ => Γx = .ext Γ →
        ∀ Αw : BC.LftSet, (∀ β ∈ Α, BC.LftDead Γwf β ∨ β ∈ Αw) →
        v.WellFormed D Δ Γwf Αw true →
        ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value},
        BC.Ctx.Le Γ Γ' ∧ BC.Ctx.Le Γwf Γ' → Value.SatBelowMode Γ' ∅ m v → m.IsShared →
        VTC D Δ Γ' m v τ → SharedSubtypeVT D Δ Γ' m v' τ)
    case refl =>
      intro Α Λ v v' hv hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v'
      exact hc.toVT
    case fnPtr =>
      intro Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' hshape hsubFn
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v; subst v'
      cases hc with
      | fnPtr hτ hs =>
          /- The view is anchored on the pinned initial visible type, which
             `Subtype-FnPtr` does not change. -/
          exact .fnPtr rfl hτ hs
    case transRule =>
      intro Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx
      have hshared₁ := ih₀₁ rfl Αw hret hwf hP hH hm hc
      have hwf₁ := Value.WellFormed.subtype_of_le_retarget hD hΓwf hwfΓ hret hwf h₀₁
      exact lift h₁₂ Αw hret hwf₁ (ih₁₂ rfl Αw hret hwf₁) hP (hH.subtype h₀₁) hm
        hshared₁
    case literalValue =>
      intro Α Λ v v' lit hv hv' hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v; subst v'
      cases hc with
      | lit hτ hs => exact .lit rfl hτ hs
    case symbolicElim =>
      intro Α Λ v v' s v_lit hv hv' hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v; subst v'
      cases hc with
      | symbolicElim hτ hs => exact .symbolicElim rfl hτ hs
      | symbolicSubtype hτ hs => exact .symbolicSubtype rfl hτ hs
    case symbolicSubtype =>
      intro Α Λ v v' s vis v_lit v'_lit hv hv' hsubLit ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      cases hc with
      | symbolicElim hτ hs =>
          exact .symbolicElim rfl hτ
            (lift hsubLit Αw hret (by trivial) (ih rfl Αw hret (by trivial)) hP
              (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hs)
      | symbolicSubtype hτ hs =>
          exact .symbolicSubtype rfl hτ
            (lift hsubLit Αw hret (by trivial) (ih rfl Αw hret (by trivial)) hP
              (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hs)
    case ifThenElse =>
      intro Α Λ source target v v' s b τ_i_0 τ₁ τ'₁ hsrc htgt hsubInner hτ ih
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst source; subst target
      cases hc with
      | ifThenElseTrue hτ' hs hc' =>
          subst hτ'
          exact .ifThenElseTrue rfl rfl
            (lift hsubInner Αw hret hwf.1 (ih rfl Αw hret hwf.1) hP
          (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hs) hc'
      | ifThenElseFalse hτ' hc' hs =>
          subst hτ'
          exact .ifThenElseFalse rfl rfl hc'
            (lift hsubInner Αw hret hwf.1 (ih rfl Αw hret hwf.1) hP
          (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hs)
    case mutBorrow =>
      intro Α Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c
        hv hv' hα hpromise hsubInner ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      have hretC := BC.LftSet.filterLe_ctxLe_kept_to (μ := some α₀) hΓwf hret
      cases hc with
      | mutBorrow hτ hge hcompat hinner =>
          exact .mutBorrow rfl hτ hge hcompat
            (lift hsubInner _ hretC hwf.2.2.2.1 (ih rfl _ hretC hwf.2.2.2.1) hP
              Value.SatBelowMode.modeStrict hm.strict_isShared hinner)
      | mutBorrowExists hτ hmρ hγ hβ hcompat hinner hs =>
          exact .mutBorrowExists rfl hτ hmρ hγ hβ hcompat
            (lift hsubInner _ hretC hwf.2.2.2.1 (ih rfl _ hretC hwf.2.2.2.1) hP
              (hH.crossMutBorrow hmρ hγ) (hm.cross_isShared _ _) hinner) hs
    case deadMutBorrow =>
      intro Α Λ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c ηs hv hv' hα
        hpromise hcurrent hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      cases hc with
      | deadMutBorrow hτ hge hpromise' hcurrent' =>
          /- The view only reads the pinned initial views, which
             `Subtype-DeadMutableBorrow` keeps; the view lifetime is dead, being
             below the dead retained lifetime, hence below any lifetime. -/
          exact .deadMutBorrow rfl hτ
            (BC.LftLe.deadLe (BC.LftDead.leDead (hP.2.lftDead hwf.2.1) hge))
            hpromise' hcurrent'
      | deadMutBorrowExists hτ hmρ hge hcompat hview =>
          /- The pinned chain starts at the value's lifetime `α^?`, which the step lowers
             to `β^?`: prepend the step `&β^? mut … ≤ &α^? mut …` in `ext(Γ)` (`α^?` dead). -/
          have hαd : BC.LftDead Γ'.toLftCtx α := hP.2.lftDead hwf.2.1
          subst hmρ
          obtain ⟨hpc, -, hwfP, -, hsub, hshr, hwfC₀⟩ := hwf
          exact .deadMutBorrowExists rfl hτ rfl
            (BC.LftLe.deadLe (BC.LftDead.leDead hαd hge)) hcompat
            (Pin.cons hD (pinnedMB_wf hD hpc hwfP hsub hshr hwfC₀) (deadLower_step hαd) hview)
    case cyclicMutBorrow =>
      intro Α Λ v v' ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c v'_c Yc hv hv'
        hα hpromise hcurrent hYc hYcd hcontent htype ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      cases hc with
      | cyclicMutBorrow hτ hαB hpromiseS hsharedC =>
          /- As for `Subtype-DeadMutableBorrow`: the view reads the unchanged pins. -/
          exact .cyclicMutBorrow rfl hτ
            (BC.LftLe.deadLe (BC.LftDead.leDead (hP.2.lftDead hwf.2.1) hαB))
            hpromiseS hsharedC
      | cyclicMutBorrowExists hτ hmρ hαB hcompat hview =>
          -- as for the dead mutable borrow
          have hαd : BC.LftDead Γ'.toLftCtx α := hP.2.lftDead hwf.2.1
          subst hmρ
          obtain ⟨hpc, -, -, -, hwfP, -, hsub, hshr, hwfC₀⟩ := hwf
          exact .cyclicMutBorrowExists rfl hτ rfl
            (BC.LftLe.deadLe (BC.LftDead.leDead hαd hαB)) hcompat
            (Pin.cons hD (pinnedMB_wf hD hpc hwfP hsub hshr hwfC₀) (deadLower_step hαd) hview)
    case shrBorrow =>
      intro Α Λ v v' ℓ α₀ τ₀ α β τ_b τ'_b hv hv' hα hstored
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v; subst v'
      cases hc with
      | shrBorrow hτ hge hview => exact .shrBorrow rfl hτ hge hview
    case deadShrBorrow =>
      intro Α Λ v v' α β τ₀ τ_b τ'_b hv hv' hα hstored
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      cases hc with
      | deadShrBorrow hτ hge hview =>
          /- As for `Subtype-DeadMutableBorrow`; the whole-borrow premise is moved
             from the dead `α^?` to the dead `β^?` by ExtSubtype-SharedBorrow. -/
          have hdead := hP.2.lftDead hwf.2.1
          refine .deadShrBorrow rfl hτ
            (BC.LftLe.deadLe (BC.LftDead.leDead hdead hge)) (BC.ExtSubtype.trans_ext ?_ hview)
          exact .shrBorrow rfl rfl (BC.LftLe.deadLe hdead)
            ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
            (by rw [BC.ExtLftCtx.seal_ext]; exact BC.ExtSubtype.refl_ext _)
    case mutLoan =>
      intro Α Λ v v' vis vis' ℓ α₀ α β τ_f τs τs' hv hv' hα hprefix
        hseq hdead hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v; subst v'
      obtain ⟨suffix, rfl⟩ := hprefix
      have hmem' : ∀ {τ_view : BC.Value}, τ_view ∈ τ_f :: τs →
          τ_view ∈ τ_f :: (τs ++ suffix) := by
        intro τ_view hmem
        simp only [List.mem_cons, List.mem_append] at hmem ⊢
        rcases hmem with hmem | hmem
        · exact Or.inl hmem
        · exact Or.inr (Or.inl hmem)
      cases hc with
      | mutLoan hge hmem hview => exact .mutLoan rfl hge (hmem' hmem) hview
      | mutLoanExists hmρ hge hmem hview => exact .mutLoanExists rfl hmρ hge (hmem' hmem) hview
    case cyclicMutLoan =>
      intro Α Λ v v' vis vis' ℓ Α_c α β τ_f τs τs' hv hv' hα hprefix
        hseq hdead hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v; subst v'
      /- `SharedSubtype-CyclicMutableLoan` puts no constraint on the view's
         lifetime, so raising it by `Subtype-CyclicMutableLoan` preserves every
         view. -/
      obtain ⟨suffix, rfl⟩ := hprefix
      cases hc with
      | cyclicMutLoan hmem hview =>
          exact .cyclicMutLoan rfl
            (by
              simp only [List.mem_cons, List.mem_append] at hmem ⊢
              rcases hmem with hmem | hmem
              · exact Or.inl hmem
              · exact Or.inr (Or.inl hmem))
            hview
    case virtualMutLoan =>
      intro Α Λ v v' v_inner v'_inner α₀ α β τ_f τs τs'
        hv hv' hα hprefix hsubInner hseq hbase hforget ih
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      obtain ⟨suffix, rfl⟩ := hprefix
      have hmem' : ∀ {τ_view : BC.Value}, τ_view ∈ τ_f :: τs →
          τ_view ∈ τ_f :: (τs ++ suffix) := by
        intro τ_view hmem
        simp only [List.mem_cons, List.mem_append] at hmem ⊢
        rcases hmem with hmem | hmem
        · exact Or.inl hmem
        · exact Or.inr (Or.inl hmem)
      cases hc with
      | virtualMutLoan hge hmem hview => exact .virtualMutLoan rfl hge (hmem' hmem) hview
      | virtualMutLoanExists hmρ hge hmem hview =>
          exact .virtualMutLoanExists rfl hmρ hge (hmem' hmem) hview
      | virtualMutLoanSkip hinner =>
          exact .virtualMutLoanSkip rfl
            (lift hsubInner Αw hret hwf.1 (ih rfl Αw hret hwf.1) hP
          (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hinner)
    case fakeMutLoan =>
      intro Α Λ v v' v_inner v'_inner α β hv hv' hα hsubInner ih
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      have hinnerLift : ∀ {Γ'' : LftCtx} {m'' : BC.ExtSubtypeMode} {τ'' : BC.Value},
          BC.Ctx.Le Γ Γ'' ∧ BC.Ctx.Le Γwf Γ'' → Value.SatBelowMode Γ'' ∅ m'' v_inner →
          m''.IsShared →
          SharedSubtypeVT D Δ Γ'' m'' _ τ'' → SharedSubtypeVT D Δ Γ'' m'' _ τ'' :=
        fun hP' hH' hm' h => lift hsubInner Αw hret hwf (ih rfl Αw hret hwf) hP' hH' hm' h
      cases hc with
      | fakeMutLoan hτ hge hinner =>
          subst hτ
          exact .mutLoanRight rfl (.fakeMutLoanSkip rfl
            (hinnerLift (hPkill _ _ hP) Value.SatBelowMode.sharedStrict
              BC.ExtSubtypeMode.isShared_sharedStrict
              ((hm.strict_eq ▸ hinner).mono_of_wf hD hwf
                (LftCtx.kill_toLftCtx Γ' _ ▸ BC.Ctx.Le.kill_self _ _))))
      | fakeMutLoanExists hτ hmρ hge hinner =>
          subst hτ
          exact .mutLoanRight rfl (.fakeMutLoanSkip rfl
            (hinnerLift (hPkill _ _ hP) Value.SatBelowMode.sharedStrict
              BC.ExtSubtypeMode.isShared_sharedStrict
              (hinner.mono_of_wf hD hwf
                (LftCtx.kill_toLftCtx Γ' _ ▸ BC.Ctx.Le.kill_self _ _))))
      | fakeMutLoanSkip hinner =>
          exact .fakeMutLoanSkip rfl (hinnerLift hP (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hinner)
    case virtualMutLoanDeadLeft =>
      intro Α Λ v v' v_inner α₀ α τ_f τs vl
        hv hdead hlen hfirst hlast hsubs htos ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v
      have hwfs : ∀ i, (hi : i ≤ (τ_f :: τs).length) →
          Value.WellFormed D Δ Γwf Αw
            (vl.get ⟨i, by rw [hlen]; omega⟩) true := by
        intro i hi
        induction i with
        | zero =>
            simpa [hfirst] using hwf.1
        | succ i ihIndex =>
            exact Value.WellFormed.subtype_of_le_retarget hD hΓwf hwfΓ hret
              (ihIndex (Nat.le_of_succ_le hi))
              (hsubs i (Nat.lt_of_succ_le hi))
      have hHv : Value.SatBelowMode Γ' ∅ m v_inner :=
        hH.child (fun _ => by simp [Value.sharedHiddenConstraints])
      have hhids : ∀ i, (hi : i ≤ (τ_f :: τs).length) → ∀ m',
          Value.sharedHiddenConstraints Γ' m' (vl.get ⟨i, by rw [hlen]; omega⟩) ⊆
            Value.sharedHiddenConstraints Γ' m' v_inner := by
        intro i hi
        induction i with
        | zero => intro m'; simp [hfirst]
        | succ i ihIndex =>
            intro m'
            exact ((hsubs i (Nat.lt_of_succ_le hi)).sharedHiddenConstraints_subset Γ' m').trans
              (ihIndex (Nat.le_of_succ_le hi) m')
      have hstep : ∀ i (hi : i < (τ_f :: τs).length),
          SharedSubtypeVT D Δ Γ' m (vl.get ⟨i, by rw [hlen]; omega⟩) τ →
          SharedSubtypeVT D Δ Γ' m (vl.get ⟨i + 1, by rw [hlen]; omega⟩) τ :=
        fun i hi h => lift (hsubs i hi) Αw hret (hwfs i (Nat.le_of_lt hi))
          (ih i hi rfl Αw hret (hwfs i (Nat.le_of_lt hi))) hP
          (hHv.sub (fun _ => hhids i (Nat.le_of_lt hi) _)) hm h
      /- The anchor: a value whose conversion is the stored view `τ_view` is seen
         at `&mut_loan β τ_view` (SharedSubtype-MutableLoan-Right over its own
         conversion), hence at `τ` by the view premise. -/
      have hanchor : ∀ {β : Option Lifetime} {τ_view : BC.Value},
          BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m (.mutLoan β τ_view) τ →
          ∀ {w : Value} {ad : Bool}, w.WellFormed D Δ Γwf Αw ad →
          w.toBC = τ_view →
          (∀ m', Value.sharedHiddenConstraints Γ' m' w ⊆
            Value.sharedHiddenConstraints Γ' m' v_inner) →
          SharedSubtypeVT D Δ Γ' m w τ := by
        intro β τ_view hview w ad hwfa htoa hwH
        have hexact := hwfa.shared_toBC BC.ExtSubtypeMode.isShared_sharedStrict hD
          Value.SatBelowMode.sharedStrict
        rw [htoa] at hexact
        exact (SharedSubtypeVTB.trans_mutLoanRight (U := []) hD hm hwfa (hHv.sub (fun _ => hwH _))
          (hexact.mono_of_wf hD hwfa (hPkill Γ' β hP).2) hview).toVT
      cases hc with
      | virtualMutLoan hge hmem hview =>
          exact SharedSubtypeVT.chain_from_stored_view_retarget_hid hD
            hlen hfirst hlast hsubs htos (fun i hi _ hsharedi => hstep i hi hsharedi)
            hΓwf hwfΓ hret hwf.1 hmem (hanchor hview)
      | virtualMutLoanExists hmρ hge hmem hview =>
          exact SharedSubtypeVT.chain_from_stored_view_retarget_hid hD
            hlen hfirst hlast hsubs htos (fun i hi _ hsharedi => hstep i hi hsharedi)
            hΓwf hwfΓ hret hwf.1 hmem (hanchor hview)
      | virtualMutLoanSkip hinner =>
          have hsharedChain : ∀ i, (hi : i ≤ (τ_f :: τs).length) →
              SharedSubtypeVT D Δ Γ' m
                (vl.get ⟨i, by rw [hlen]; omega⟩) τ := by
            intro i hi
            induction i with
            | zero =>
                simpa [hfirst] using hinner
            | succ i ihIndex =>
                exact hstep i (Nat.lt_of_succ_le hi) (ihIndex (Nat.le_of_succ_le hi))
          have hfinal :=
            hsharedChain (τ_f :: τs).length (Nat.le_refl _)
          simpa only [List.get_eq_getElem, hlast] using hfinal
    case fakeMutLoanDeadLeft =>
      intro Α Λ v v' v_inner α hv hdead hsubInner ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v
      have hinnerLift : ∀ {Γ'' : LftCtx} {m'' : BC.ExtSubtypeMode} {τ'' : BC.Value},
          BC.Ctx.Le Γ Γ'' ∧ BC.Ctx.Le Γwf Γ'' → Value.SatBelowMode Γ'' ∅ m'' v_inner →
          m''.IsShared →
          SharedSubtypeVT D Δ Γ'' m'' _ τ'' → SharedSubtypeVT D Δ Γ'' m'' _ τ'' :=
        fun hP' hH' hm' h => lift hsubInner Αw hret hwf (ih rfl Αw hret hwf) hP' hH' hm' h
      cases hc with
      | fakeMutLoan hτ hge hinner =>
          subst hτ
          exact .mutLoanRight rfl
            (hinnerLift (hPkill _ _ hP) Value.SatBelowMode.sharedStrict
              BC.ExtSubtypeMode.isShared_sharedStrict
              ((hm.strict_eq ▸ hinner).mono_of_wf hD hwf
                (LftCtx.kill_toLftCtx Γ' _ ▸ BC.Ctx.Le.kill_self _ _)))
      | fakeMutLoanExists hτ hmρ hge hinner =>
          subst hτ
          exact .mutLoanRight rfl
            (hinnerLift (hPkill _ _ hP) Value.SatBelowMode.sharedStrict
              BC.ExtSubtypeMode.isShared_sharedStrict
              (hinner.mono_of_wf hD hwf
                (LftCtx.kill_toLftCtx Γ' _ ▸ BC.Ctx.Le.kill_self _ _)))
      | fakeMutLoanSkip hinner => exact hinnerLift hP (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hinner
    case shrLoan =>
      intro Α Λ v v' v_inner v'_inner vis vis' ℓ α β hv hv' _ _ _
        hsubInner ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      /- The payload's well-formedness index is the *source*'s
         (`if vis then insert α Α else Α`), while the sub-derivation runs at the
         *target*'s (`if vis' then insert β Α else Α`). Both are kept in
         `α :: β :: Αw`, at which the source payload is well formed too. -/
      have hwfInner : v_inner.WellFormed D Δ Γwf (insert α (insert β Αw)) true := by
        obtain ⟨-, hwfSrc⟩ := hwf
        cases vis with
        | true =>
            exact hwfSrc.mono_alpha
              (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
        | false =>
            exact hwfSrc.mono_alpha
              ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      have hretInner : ∀ γ ∈ (if vis' = true then insert β Α else Α),
          BC.LftDead Γwf γ ∨ γ ∈ insert α (insert β Αw) := by
        intro γ hγ
        cases vis' with
        | true =>
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · exact (hret γ hγ).imp_right
                (fun h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
        | false =>
            exact (hret γ hγ).imp_right
              (fun h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have hinnerLift : ∀ {Γ'' : LftCtx} {m'' : BC.ExtSubtypeMode} {τ'' : BC.Value},
          BC.Ctx.Le Γ Γ'' ∧ BC.Ctx.Le Γwf Γ'' → Value.SatBelowMode Γ'' ∅ m'' v_inner →
          m''.IsShared →
          SharedSubtypeVT D Δ Γ'' m'' _ τ'' → SharedSubtypeVT D Δ Γ'' m'' _ τ'' :=
        fun hP' hH' hm' h => lift hsubInner _ hretInner hwfInner (ih rfl _ hretInner hwfInner) hP' hH' hm' h
      cases hc with
      | shrLoan hτ hinner => exact .shrLoan rfl hτ (hinnerLift hP (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hinner)
      | shrLoanLeft hinner => exact .shrLoanLeft rfl (hinnerLift hP (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hinner)
    case shrLoanDeadLeft =>
      intro Α Λ v v' v_inner vis ℓ α hv hdead hsubInner ih
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v
      /- Dropping a shared loan of a dead lifetime moves the payload from
         `insert α Α` back to `Α`; the loan's own deadness is what justifies
         every hidden loan below that was justified by `α`. -/
      have hwfInner : v_inner.WellFormed D Δ Γwf Αw true := by
        obtain ⟨-, hwfSrc⟩ := hwf
        cases vis with
        | false => exact hwfSrc
        | true =>
            refine hwfSrc.change_alpha_core (.of_kept fun γ hγ => ?_)
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact Or.inl (hΓwf.lftDead
                (by simpa only [BC.LftVar.monadLift_eq_ofOpt, BC.ExtLftCtx.ext_ctx] using hdead))
            · exact Or.inr hγ
      have hinnerLift : ∀ {Γ'' : LftCtx} {m'' : BC.ExtSubtypeMode} {τ'' : BC.Value},
          BC.Ctx.Le Γ Γ'' ∧ BC.Ctx.Le Γwf Γ'' → Value.SatBelowMode Γ'' ∅ m'' v_inner →
          m''.IsShared →
          SharedSubtypeVT D Δ Γ'' m'' _ τ'' → SharedSubtypeVT D Δ Γ'' m'' _ τ'' :=
        fun hP' hH' hm' h => lift hsubInner Αw hret hwfInner (ih rfl Αw hret hwfInner) hP' hH' hm' h
      cases hc with
      | shrLoan hτ hinner =>
          subst hτ
          exact .shrLoanRight rfl (hinnerLift hP (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hinner)
      | shrLoanLeft hinner => exact hinnerLift hP (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hinner
    case shrLoanRight =>
      intro Α Λ v v' v_inner v'_inner vis ℓ α hv hv' hfresh
        _hvalueFresh hguard hsubInner ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      have hwfInner :
          v_inner.WellFormed D Δ Γwf (if vis = true then insert α Αw else Αw)
            true := by
        cases vis with
        | true => exact hwf.mono_alpha (Finset.subset_insert _ _)
        | false => exact hwf
      have hretInner : ∀ γ ∈ (if vis = true then insert α Α else Α),
          BC.LftDead Γwf γ ∨ γ ∈ (if vis = true then insert α Αw else Αw) := by
        intro γ hγ
        cases vis with
        | true =>
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact Or.inr (Finset.mem_insert_self _ _)
            · exact (hret γ hγ).imp_right Finset.mem_insert_of_mem
        | false => exact hret γ hγ
      exact .shrLoanLeft rfl
        (lift hsubInner _ hretInner hwfInner (ih rfl _ hretInner hwfInner) hP
          hH hm hc.toVT)
    case box =>
      intro Α Λ v v' v_inner v'_inner hv hv' hsubInner ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      cases hc with
      | box hτ hinner =>
          exact .box rfl hτ (lift hsubInner Αw hret hwf (ih rfl Αw hret hwf) hP
          (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hinner)
    case tuple =>
      intro Α Λ v v' vs vs' hv hv' hlen hsubs ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      cases hc with
      | tuple hτ hlenShared hshareds =>
          refine .tuple rfl hτ (hlen.symm.trans hlenShared) (fun i hi => ?_)
          have hiSource : i < vs.length := by omega
          have hwfi := Values.WellFormed.get hwf i hiSource
          exact lift (hsubs i hiSource) Αw hret hwfi (ih i hiSource rfl Αw hret hwfi) hP
            (hH.sub (fun _ => Value.sharedHiddenConstraints_tuple_subset i hiSource)) hm
            (hshareds i hiSource)
    case bot =>
      intro Α Λ v v' v_inner v'_inner τ_b hv hv' hsubInner
        hforget hcompat ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      exact .botEnter rfl
        (lift hsubInner Αw hret hwf (ih rfl Αw hret hwf) hP
          hH hm hc.toVT)
    case botBotEmpty =>
      intro Α Λ v v' τ₀ τ₁ hv hv' hcompat hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v; subst v'
      cases hc with
      | botBot hτ hview => exact .botBot rfl hτ (BC.Compat.trans (BC.Compat.symm hcompat) hview)
    case botBotValue =>
      intro Α Λ v v' v_inner w_inner τ₀ τ₁ hv hv' hcompat
        hsubInner hforget hinnerCompat ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      cases hc with
      | botBot hτ hview => exact .botBot rfl hτ (BC.Compat.trans (BC.Compat.symm hcompat) hview)
      | botEnter hinner =>
          exact .botEnter rfl
            (lift hsubInner Αw hret hwf.2.2.1 (ih rfl Αw hret hwf.2.2.1) hP
          (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hinner)
    case virtualMutLoanRight =>
      intro Α Λ v v' v_inner v'_inner α τ_f τs hv hv'
        hlive hsubInner hforget hbase hseq ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      exact .virtualMutLoanSkip rfl
        (lift hsubInner Αw hret hwf (ih rfl Αw hret hwf) hP
          hH hm hc.toVT)
    case fakeMutLoanRight =>
      intro Α Λ v v' v_inner v'_inner α hv hv' hsubInner ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      exact .fakeMutLoanSkip rfl
        (lift hsubInner Αw hret hwf (ih rfl Αw hret hwf) hP
          hH hm hc.toVT)
    case adt =>
      intro Α Λ v v' T n cons cons' αs αs' τs τs' vs vs' ηs
        hv hv' hshape hshape' hlenτ hcompatτ hbcsub hlen hfieldsub hfieldTypes ih
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      have hfield : ∀ k (hk : k < vs.length) {τ' : BC.Value},
          SharedSubtypeVT D Δ Γ' m vs[k] τ' →
          SharedSubtypeVT D Δ Γ' m (vs'[k]'(by omega)) τ' := by
        intro k hk τ' h
        have hwfk := Values.WellFormed.get hwf.2.1 k hk
        exact lift (hfieldsub k hk) Αw hret hwfk (ih k hk rfl Αw hret hwfk) hP
          (hH.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk)) hm h
      cases hc with
      | adt hτ hd hlenα hlenτV hcompat hn hη hηρ hftEq hlenf hfields =>
          /- Metadata compatibility composes across the two layouts without
             imposing a semantic comparison on folded lifetime headers; the field
             premise is transported by the `Subtype-Adt` field sub-derivations. -/
          exact .adt rfl hτ hd hlenα (hlenτ.symm.trans hlenτV)
            (fun j hj => (hcompatτ j (by omega)).symm.trans (hcompat j (by omega)))
            hn hη hηρ hftEq (by omega)
            (fun k hk hk' => hfield k (by omega) (hfields k (by omega) hk'))
      | adtView hτ hmρ hd hlenα hlenτV hcompat hn hftEq hlenf hfields =>
          exact .adtView rfl hτ hmρ hd hlenα (hlenτ.symm.trans hlenτV)
            (fun j hj => (hcompatτ j (by omega)).symm.trans (hcompat j (by omega)))
            hn hftEq (by omega)
            (fun k hk hk' => hfield k (by omega) (hfields k (by omega) hk'))
      | cons hτ hlenτV hbccompat hlenμ hfieldsv =>
          exact .cons rfl hτ (hlenτ.symm.trans hlenτV)
            (fun j hj => (hcompatτ j (by omega)).symm.trans (hbccompat j (by omega)))
            (hlen.symm.trans hlenμ)
            (fun k hk => hfield k (by omega) (hfieldsv k (by omega)))
    case resLoan =>
      intro Α Λ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
        hv hv' ha hb hp hi hpre hs hd hf ht hvis ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      have hretC := BC.LftSet.filterLe_ctxLe_kept_to (μ := some α₀) hΓwf hret
      have hcLift : ∀ {Γ'' : LftCtx} {m'' : BC.ExtSubtypeMode} {τ'' : BC.Value},
          BC.Ctx.Le Γ Γ'' ∧ BC.Ctx.Le Γwf Γ'' → Value.SatBelowMode Γ'' ∅ m'' c →
          m''.IsShared →
          SharedSubtypeVT D Δ Γ'' m'' _ τ'' → SharedSubtypeVT D Δ Γ'' m'' _ τ'' :=
        fun hP' hH' hm' h => lift hi _ hretC hwf.2.2.2.1 (ih rfl _ hretC hwf.2.2.2.1) hP' hH' hm' h
      have hwfP := hwf.2.2.2.2.2.2.2.2.2.1
      have hpc := hp.toCompatRec_target hD hwfP.toL (BC.Value.WellFormed.closed _ hwfP)
      have hmem' : ∀ {τ_view : BC.Value}, τ_view ∈ f :: ts → τ_view ∈ f :: ts' :=
        fun hmem => List.mem_cons.mpr
          ((List.mem_cons.mp hmem).imp_right (fun hm => hpre.sublist.subset hm))
      cases hc with
      | resLoan ha₀ hb₀ hp₀ hcurrent hmem hview =>
          exact .resLoan rfl ha₀ hb₀ (hpc.trans hp₀)
            (hcLift hP Value.SatBelowMode.modeStrict hm.strict_isShared hcurrent) (hmem' hmem) hview
      | resLoanExists hmρ hμ ha₀ hb₀ hp₀ hcurrent hmem hview =>
          refine .resLoanExists rfl hmρ hμ ha₀ hb₀ (hpc.trans hp₀) ?_ (hmem' hmem) hview
          -- TODO(exadt-w1): SharedSubtype-ReservedLoan-Exists checks the content at
          -- `cross(Γ', shared-exists(μ), α')` with `ρ ≤ μ`: lifting it needs the hidden
          -- constraints of the content below `cross(μ, α')`
          -- (`SatBelowMode Γ' ∅ (cross(μ, α')) c`), while `hH.crossResLoan` only provides
          -- them below `cross(ρ, α')`. The bounded judgement `SharedSubtypeVTB` with
          -- `SatBelowModes` at the bound covers it.
          sorry
    case resBorrow =>
      intro Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' ha hb hpre hs hf hres
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v; subst v'
      have hmem' : ∀ {τ_view : BC.Value}, τ_view ∈ p :: ts → τ_view ∈ p :: ts' :=
        fun hmem => List.mem_cons.mpr
          ((List.mem_cons.mp hmem).imp_right (fun hm => hpre.sublist.subset hm))
      cases hc with
      | resBorrow ha₀ hb₀ hmem hc' hview => exact .resBorrow rfl ha₀ hb₀ (hmem' hmem) hc' hview
      | resBorrowExists hmρ ha₀ hb₀ hmem hc' hview =>
          exact .resBorrowExists rfl hmρ ha₀ hb₀ (hmem' hmem) hc' hview
    case cyclicResLoan =>
      intro Α Λ v v' c c' vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hb hpre hs hd hcontent _ ih
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v; subst v'
      have hmem' : ∀ {τ_view : BC.Value}, τ_view ∈ f :: ts → τ_view ∈ f :: ts' :=
        fun hmem => List.mem_cons.mpr
          ((List.mem_cons.mp hmem).imp_right (fun hm => hpre.sublist.subset hm))
      cases hc with
      | cyclicResLoan hb₀ hmem hview => exact .cyclicResLoan rfl hb₀ (hmem' hmem) hview
      | cyclicResLoanExists hmρ hb₀ hmem hview =>
          exact .cyclicResLoanExists rfl hmρ hb₀ (hmem' hmem) hview
    case cyclicResBorrow =>
      intro Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts' hv hv' hb hpre hf hs
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v; subst v'
      have hmem' : ∀ {τ_view : BC.Value}, τ_view ∈ p :: ts → τ_view ∈ p :: ts' :=
        fun hmem => List.mem_cons.mpr
          ((List.mem_cons.mp hmem).imp_right (fun hm => hpre.sublist.subset hm))
      cases hc with
      | cyclicResBorrow hτ hb₀ hmem hc' hview =>
          exact .cyclicResBorrow rfl hτ hb₀ (hmem' hmem) hc' hview
      | cyclicResBorrowExists hτ hmρ hb₀ hmem hc' hview =>
          exact .cyclicResBorrowExists rfl hτ hmρ hb₀ (hmem' hmem) hc' hview
    case activatedResLoanRight =>
      intro Α Λ v v' α β p c f ηs hv hd hpc hcf ht hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v'
      exact .activatedResLoanSkip rfl hc.toVT
    case activatedResBorrowRight =>
      intro Α Λ v v' α β p f hv ht hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst v'
      exact .activatedResBorrowSkip rfl hc.toVT
    case activatedResLoan =>
      intro Α Λ v v' l l' α α' β β' p p' c c' f f' ηs hv hv' hs hd hi ht ih
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      have hpayload := hc.toVT.activatedLoan_payload_aux hD rfl hwf
      exact .activatedResLoanSkip rfl
        (lift hi Αw hret hwf.2.2.1 (ih rfl Αw hret hwf.2.2.1) hP
          (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hpayload)
    case activatedResBorrow =>
      intro Α Λ v v' b b' α α' β β' p p' f f' hv hv' hs hi ht ih
        hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      have hpayload := hc.toVT.activatedBorrow_payload_aux hD rfl hwf
      exact .activatedResBorrowSkip rfl
        (lift hi Αw hret hwf.2.1 (ih rfl Αw hret hwf.2.1) hP
          (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm hpayload)
    case activatedResLoanLeft =>
      intro Α Λ v v' l α β p c f ηs X v₀ hv hv' hX hf hd hi ht ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      exact .ghost rfl (lift hi Αw hret hwf.2.2.1 (ih rfl Αw hret hwf.2.2.1) hP
          (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm
        (hc.toVT.activatedLoan_payload_aux hD rfl hwf))
    case activatedResBorrowLeft =>
      intro Α Λ v v' b α β p f hv hd hi ht ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v
      exact lift hi Αw hret hwf.2.1 (ih rfl Αw hret hwf.2.1) hP
          (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm
        (hc.toVT.activatedBorrow_payload_aux hD rfl hwf)
    case ghost =>
      intro Α Λ v v' v₀ v'₀ ηs hv hv' hs ih hΓx Αw hret hwf Γ' m τ hP hH hm hc
      subst hΓx; subst v; subst v'
      cases hc with
      | ghost h0 => exact .ghost rfl (lift hs Αw hret hwf (ih rfl Αw hret hwf) hP
          (hH.child (fun _ => by simp [Value.sharedHiddenConstraints])) hm h0)
  exact lift hsub Αw hret hwf (key hsub rfl Αw hret hwf) ⟨hΓΓ', hWfΓ'⟩ hsat hm hshared

/-- Shared views are preserved by a subtyping step of a well-formed value, in
    `shared-exists(ρ)` when the hidden constraints recorded for the value in
    `shared-exists(λ)` hold for every `λ ≤ ρ` (`Value.SatBelowMode`, path-sensitive; restated
    helper: false without it, S-ADT: the retained value of a dead virtual loan is seen
    through its stored view in the loan's mode). -/
theorem SharedSubtypeVT.subtype {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hm : m.IsShared)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hsat : Value.SatBelowMode Γ ∅ m v)
    (hshared : SharedSubtypeVT D Δ Γ m v τ)
    (hsub : Subtype D Δ (.ext Γ) Α Λ v v') :
    SharedSubtypeVT D Δ Γ m v' τ :=
  SharedSubtypeVT.subtype_structural (Γ := Γ.toLftCtx) hD hm
    (BC.Ctx.Le.refl _) (BC.Ctx.Le.refl _) (BC.Ctx.Le.refl _) (BC.Ctx.Le.refl _)
    (fun _ hβ => Or.inr hβ) hwf.to_allowDead hsat hshared hsub

theorem SharedSubtypeVT.subtype_of_le {Δ : TyVarCtx} {Γ : BC.LftCtx} {Γ' Γwf : LftCtx}
    {m : BC.ExtSubtypeMode}
    {Α : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hm : m.IsShared)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf) (hwfΓ : BC.Ctx.Le Γwf Γ)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hwf : v.WellFormed D Δ Γwf Α allowDead)
    (hsat : Value.SatBelowMode Γ' ∅ m v)
    (hshared : SharedSubtypeVT D Δ Γ' m v τ)
    (hsub : Subtype D Δ (.ext Γ) Α Λ v v') :
    SharedSubtypeVT D Δ Γ' m v' τ :=
  SharedSubtypeVT.subtype_structural hD hm
    hΓΓ' hΓwf hwfΓ hWfΓ' (fun _ hβ => Or.inr hβ)
    hwf.to_allowDead hsat hshared hsub

/-- `SharedSubtypeVT.subtype_of_le` with the value well formed at a set `Αw`
    that covers the subtyping set `Α`. -/
theorem SharedSubtypeVT.subtype_of_le_retarget {Δ : TyVarCtx} {Γ : BC.LftCtx} {Γ' Γwf : LftCtx}
    {m : BC.ExtSubtypeMode}
    {Α Αw : BC.LftSet} {Λ : Finset LoanId} {allowDead : Bool}
    {v v' : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hm : m.IsShared)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓwf : BC.Ctx.Le Γ Γwf) (hwfΓ : BC.Ctx.Le Γwf Γ)
    (hWfΓ' : BC.Ctx.Le Γwf Γ')
    (hret : ∀ β ∈ Α, BC.LftDead Γwf β ∨ β ∈ Αw)
    (hwf : v.WellFormed D Δ Γwf Αw allowDead)
    (hsat : Value.SatBelowMode Γ' ∅ m v)
    (hshared : SharedSubtypeVT D Δ Γ' m v τ)
    (hsub : Subtype D Δ (.ext Γ) Α Λ v v') :
    SharedSubtypeVT D Δ Γ' m v' τ :=
  SharedSubtypeVT.subtype_structural hD hm
    hΓΓ' hΓwf hwfΓ hWfΓ' hret hwf.to_allowDead hsat hshared hsub
end BorrowCheck.LLBCA

end

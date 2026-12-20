module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitPhase
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArb332
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkRaiseDR385

/-!
# The carry of a chain walk step (R-WALKCARRY, chain kind; round 39)

`reports/bc3-inv-walkcarry.md` §1.1 column (C), `reports/bc3-inv-wrapraise.md` §3.1. A chain step
(`Value.RaiseWrap.step` at the anchor) writes, in field `k` of the anchor `K`, a raised inner fold
`K₁'` at a loan-spine path `R`; the raise is recursive down to a ⊥ or VML leaf, and raises the
headers of the inner folds. This file proves, by induction on the raise:

* the LLBCα subtyping `K ≤ K'` (Subtype-Adt folded→folded with the header premise, and
  `Subtype.write_spine` at each `R`; `Value.WellFormed.raiseField_subtype`);
* validity (fix W1), linkage, fold anchors and unreserved loans of `K'`;
* the walk tree `K ⇝ K'` crossing only the full path's nodes or nodes without a hard initial
  lifetime (`Value.walkTree_writeAt_spineS`, a copy of `Value.walkTree_writeAt_spine` with a leaf
  walk crossing a path of its own);
* the correspondence of the mutable borrows of `K'` with those of `K` (`Value.MbCorr`): same
  content off the full path and below the leaf, the crossed ones on the full path, the folds
  above them kept with their hidden lifetimes;

and, at the environment level, the `frozen_kill_steps` and pin-premise transports
(`Env.FrozenKillStepsPreWrap.chainAt`, `Env.EndPinPremises.chainAt`) and the carry of the chain
kind (`Env.PostWalkStepC.carry`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Reads through raised fold headers -/

/-- A read strictly below a folded value does not see its header. -/
theorem Read.adt_header {T : String} {n : Nat} {c : Bool} {h h' : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {e : PathElem} {S : PathElems} {x : Value}
    (hr : Read (.adt T n c h' τs' vs ηs ζ φ) (e :: S) x) :
    Read (.adt T n c h τs vs ηs ζ φ) (e :: S) x := by
  obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
  refine Read.cons_iff.mpr ⟨d, ?_, hdr⟩
  cases e with
  | field j => exact hd
  | _ => simp [Value.childAt] at hd

/-- **A write keeps the folds strictly above the written node**, with their hidden lifetimes. -/
theorem Write.adt_prefix {v v' nv : Value} {a S : PathElems} {e : PathElem}
    (hw : Write v (a ++ e :: S) nv v') {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (ha : Read v a (.adt T n false h τs υs ηs ζ φ)) :
    ∃ υs', Read v' a (.adt T n false h τs υs' ηs ζ φ) := by
  obtain ⟨x, x', hx, hwx, hwa⟩ := Write.split hw
  obtain rfl := Read.det hx ha
  cases hwx with
  | fieldAdt hv _ _ hout _ =>
      cases hv
      subst hout
      exact ⟨_, hwa.readback⟩
  | base hp _ => cases hp
  | var hv | derefBox hv | derefMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
  | deadMutBorrow hv | deadShrBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | bot hv | shrLoan hv | activatedResBorrow hv | resLoan hv
  | activatedResLoan hv | cyclicResLoan hv | fieldTuple hv | fieldVariants hv | ifThenElse hv =>
      cases hv

/-! ### The facts of a raise -/

/-- The read of a field. -/
theorem Read.adtField_pwc {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) :
    Read (Value.adt T n c h τs vs ηs ζ φ) [.field k] vs[k] :=
  Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩

/-- A field's loans are loans of its folded value. -/
theorem Value.loanSet_field_subset {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) :
    vs[k].loanSet ⊆ (Value.adt T n c h τs vs ηs ζ φ).loanSet := by
  have hr : Read (Value.adt T n c h τs vs ηs ζ φ) [.field k] vs[k] :=
    Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩
  exact Read.loanSet_subset hr

/-- **Subtype-Adt for a raise of a folded value**: its header raised (BC header subtyping,
    argumentwise compatible), its field `k` rewritten into a subtype, the target well formed (the
    raise's re-check, W2). -/
theorem Value.WellFormed.raiseField_subtype {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} {f' : Value} (hk : k < vs.length)
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α)
    (hwf' : (Value.adt T n false (some (αs, θ₀)) τs' (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α)
    (hhdr : BC.Subtype D Δ.toBC Γ ∅ (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs.map BC.LftVar.ofOpt) τs'))
    (hcmp : ∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j])
    (hsub : ∀ Λ', Λ ⊆ Λ' → Subtype D Δ Γ Α Λ' vs[k] f') :
    Subtype D Δ Γ Α Λ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs' (vs.set k f') ηs ζ φ) := by
  obtain ⟨T_d, hT, -, -, hτs, -, -, -, -, -, -, -, -⟩ := hwf
  obtain ⟨T_d', hT', -, hhd', hτs', hn', -, hc2', -, -, hty', -, -⟩ := hwf'
  obtain rfl := hT.unique hT'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hty'
  have hlτ : τs.length = τs'.length := hτs.trans hτs'.symm
  refine .adt rfl rfl (by simp) (by simp) hlτ (fun j hj => hcmp j hj (by omega))
    (fun _ _ _ _ h h' => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h)
    (by simp) (fun j hj => ?_)
    (fun _ => ⟨T_d, αs, θ₀, rfl, by simp, hT, (hhd' αs θ₀ rfl).1, hn', (hc2' rfl).1,
      fun τf hτf j hj hj' => by
        subst hτf
        have h := hty' trivial j hj (by
          rw [BC.TypeDecl.length_fieldTypesExists, BC.Constructor.length_types]; exact hj')
        simpa only [HasType, BC.TypeDecl.fieldTypesExists, List.getElem_map,
          BC.Constructor.getElem_types] using h⟩)
  · cases h
    cases h'
    refine ⟨rfl, ?_⟩
    simpa [List.map_eq_flatMap] using hhdr.mono_alpha (Finset.empty_subset Α)
  · by_cases hjk : j = k
    · subst hjk
      simp only [List.getElem_set_self]
      exact hsub _ (Finset.subset_union_left.trans Finset.subset_union_left)
    · rw [List.getElem_set_ne (Ne.symm hjk)]
      exact .refl rfl

/-! ### The de-reservation leaf (F6″ §9.3.1) -/

section ResFlip

variable {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
  {v_c : Value} {vis : Bool} {τs_l : List BC.Ty}

/-- The de-reserved loan has the children of the reservation. -/
theorem Value.resFlip_childAt (e : PathElem) :
    (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).childAt e =
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).childAt e := by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- De-reservation keeps the validity of the lifetimes. -/
theorem Value.resFlip_allValid {Γ : BC.LftCtx}
    (h : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).AllValidLifetimes Γ) :
    (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).AllValidLifetimes Γ := by
  obtain ⟨h₁, -, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  exact ⟨h₁, BC.LftValid_none, h₃, h₄, h₅, h₆, h₇, h₈⟩

/-- De-reservation keeps the unreserved loans (and adds its own). -/
theorem Value.resFlip_resKept :
    (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).ResKept
      (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) := fun r hr => by
  simp only [Value.resFalseLoans, if_true, List.nil_append] at hr
  simp only [Value.resFalseLoans, Bool.false_eq_true, if_false, List.singleton_append,
    List.mem_cons]
  exact .inr hr

/-- De-reservation keeps the fold anchors (a reserved loan's are its content's). -/
theorem Value.resFlip_anchors {Γa : BC.LftCtx} :
    ((Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).AnchorsDead Γa →
      (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).AnchorsDead Γa) ∧
    ((Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).AnchorsContained Γa →
      (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).AnchorsContained Γa) :=
  ⟨fun h => h, fun h => h⟩

/-- **The walk of a de-reservation**: the `RL(false)` is a forgettability-source endpoint whose
    hard initial lifetime `β₀` the reservation has. -/
theorem Value.resFlip_walkTreeF {F : Value → Prop} :
    Nonempty {t : Value.WalkTreeF F (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) // t.SpineGoodF []} :=
  ⟨⟨.stop (.inr ⟨.loan, v_c, rfl⟩) (fun a ha => by
      simp only [Value.hardInitLfts, Bool.false_eq_true, if_false, Finset.mem_singleton] at ha
      subst ha
      simp [Value.hardInitLfts]),
    fun P' x hcr _ => by
      cases hcr
      exact .inr ⟨[], rfl⟩⟩⟩

end ResFlip

/-! ### The ARL-wrap leaf (F6″ ARL-WRAP, round 46) -/

/-- The validity of an ARL wrapping a valid node. -/
theorem Value.arl_allValid {Γ : BC.LftCtx} {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty}
    {N : Value} (hvl : BC.LftValid Γ α' ∧ BC.LftValid Γ β' ∧ τ_p'.ValidLifetimes Γ ∧
      τ_c'.ValidLifetimes Γ ∧ X.ValidLifetimes Γ) (hN : N.AllValidLifetimes Γ) :
    (Value.activatedResLoan α' τ_p' τ_c' β' X N).AllValidLifetimes Γ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hvl
  simp only [Value.AllValidLifetimes]
  exact ⟨h₁, h₂, hN, h₃, h₄, h₅⟩

/-- **The walk of an ARL wrap**: `wrapARL` over the unchanged node; it crosses only the ARL. -/
theorem Value.arl_walkTreeF {F : Value → Prop} (α' : Option Lifetime) (τ_p' τ_c' : BC.Ty)
    (β' : Option Lifetime) (X : BC.Ty) (N : Value) :
    Nonempty {t : Value.WalkTreeF F N (.activatedResLoan α' τ_p' τ_c' β' X N) //
      t.SpineGoodF []} :=
  ⟨⟨.wrapARL α' τ_p' τ_c' β' X (.same _), fun P' x hcr hx => by
    cases hcr with
    | wrapARL hcr' => exact (Value.WalkTreeF.not_crossed_same hcr').elim
    | wrapARLSelf => exact .inr ⟨[], rfl⟩⟩⟩


/-- **A raise is an LLBCα subtyping** (induction: Subtype-Adt at each raised fold, the field by
    `Subtype.write_spine` over the leaf's Subtype-Bot or Subtype-VirtualMutableLoan-Right, or over
    the inner raise). -/
theorem Value.RaiseWrap.subtype {Δ : TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    {Α : BC.LftSet} {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    ∀ Λ, K.loanSet ⊆ Λ → Subtype D Δ Γ Α Λ K K' := by
  induction h with
  | leafBot hk hhdr hcmp _ hwfK hP hrc hwP _ _ _ hforg hcomp _ hwfK' =>
      intro Λ hΛ
      exact Value.WellFormed.raiseField_subtype hk hwfK hwfK' hhdr hcmp fun Λ' hΛ' =>
        Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true)
          (hwfK.foldedField hk).1 hrc hwP
          ((Value.loanSet_field_subset hk).trans (hΛ.trans hΛ'))
          fun Λ'' _ => Subtype.bot_wrap hforg hcomp Λ''
  | leafVml hk hhdr hcmp _ hwfK hP hrN hwP _ hρ hforg hkt _ hwfK' =>
      intro Λ hΛ
      exact Value.WellFormed.raiseField_subtype hk hwfK hwfK' hhdr hcmp fun Λ' hΛ' =>
        Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true)
          (hwfK.foldedField hk).1 hrN hwP
          ((Value.loanSet_field_subset hk).trans (hΛ.trans hΛ'))
          fun Λ'' _ => .virtualMutLoanRight rfl rfl hρ (.refl rfl) hforg hkt trivial
  | leafRes hk hhdr hcmp _ hwfK hP hrc hwP hsub hwfK' =>
      intro Λ hΛ
      have hΛk := (Value.loanSet_field_subset hk).trans hΛ
      exact Value.WellFormed.raiseField_subtype hk hwfK hwfK' hhdr hcmp fun Λ' hΛ' =>
        Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true)
          (hwfK.foldedField hk).1 hrc hwP (hΛk.trans hΛ')
          fun Λ'' hΛ'' => hsub Λ'' ((hΛk.trans hΛ').trans hΛ'')
  | leafArl hk hhdr hcmp _ hwfK hP hrN hwP hsub _ hwfK' =>
      intro Λ hΛ
      have hΛk := (Value.loanSet_field_subset hk).trans hΛ
      exact Value.WellFormed.raiseField_subtype hk hwfK hwfK' hhdr hcmp fun Λ' hΛ' =>
        Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true)
          (hwfK.foldedField hk).1 hrN hwP (hΛk.trans hΛ')
          fun Λ'' hΛ'' => hsub Λ'' ((hΛk.trans hΛ').trans hΛ'')
  | step hk hhdr hcmp _ hwfK hR hrK₁ _ hwR hwfK' _ _ ih =>
      intro Λ hΛ
      exact Value.WellFormed.raiseField_subtype hk hwfK hwfK' hhdr hcmp fun Λ' hΛ' =>
        Subtype.write_spine hD _ hR (fun h => absurd h Bool.false_ne_true)
          (hwfK.foldedField hk).1 hrK₁ hwR
          ((Value.loanSet_field_subset hk).trans (hΛ.trans hΛ'))
          fun Λ'' hΛ'' => ih Λ'' ((Read.loanSet_subset hrK₁).trans
            ((Value.loanSet_field_subset hk).trans (hΛ.trans (hΛ'.trans hΛ''))))

/-- **A raise keeps the validity of the lifetimes** (fix W1: the raised arguments are valid). -/
theorem Value.RaiseWrap.allValid {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    K.AllValidLifetimes Γ → K'.AllValidLifetimes Γ := by
  induction h with
  | leafBot hk _ _ hval _ _ hrc hwP =>
      rintro ⟨ha₁, -, ha₃, ha₄, ha₅⟩
      have hf := vav_getElem_pwc ha₅ _ hk
      exact ⟨ha₁, hval, ha₃, ha₄, vav_set_pwc (hf.write hwP (by
        simp only [Value.AllValidLifetimes]; exact hf.read hrc)) ha₅ _⟩
  | leafVml hk _ _ hval hwfK _ hrN hwP _ hρ _ _ hvτ =>
      rintro ⟨ha₁, -, ha₃, ha₄, ha₅⟩
      have hf := vav_getElem_pwc ha₅ _ hk
      exact ⟨ha₁, hval, ha₃, ha₄, vav_set_pwc (hf.write hwP (by
        simp only [Value.AllValidLifetimes]
        exact ⟨hρ, hρ, hf.read hrN, hvτ, fun _ h => by cases h⟩)) ha₅ _⟩
  | leafRes hk _ _ hval _ _ hrc hwP =>
      rintro ⟨ha₁, -, ha₃, ha₄, ha₅⟩
      have hf := vav_getElem_pwc ha₅ _ hk
      exact ⟨ha₁, hval, ha₃, ha₄,
        vav_set_pwc (hf.write hwP (Value.resFlip_allValid (hf.read hrc))) ha₅ _⟩
  | leafArl hk _ _ hval _ _ hrN hwP _ hvl =>
      rintro ⟨ha₁, -, ha₃, ha₄, ha₅⟩
      have hf := vav_getElem_pwc ha₅ _ hk
      exact ⟨ha₁, hval, ha₃, ha₄,
        vav_set_pwc (hf.write hwP (Value.arl_allValid hvl (hf.read hrN))) ha₅ _⟩
  | step hk _ _ hval _ _ hrK₁ _ hwR _ _ _ ih =>
      rintro ⟨ha₁, -, ha₃, ha₄, ha₅⟩
      have hf := vav_getElem_pwc ha₅ _ hk
      exact ⟨ha₁, hval, ha₃, ha₄, vav_set_pwc (hf.write hwR (ih (hf.read hrK₁))) ha₅ _⟩

section Linked

variable {Δ : TyVarCtx} {Γ' : BC.LftCtx} {Ω : Env}

/-- Linkage of the mutable borrows read below a node. -/
theorem Value.MutBorrowLinked.below {v w : Value} {R : PathElems}
    (hv : v.MutBorrowLinked D Δ Γ' Ω) (hr : Read v R w) : w.MutBorrowLinked D Δ Γ' Ω :=
  fun hr' => hv (hr.append hr')

/-- Linkage of the shared borrows read below a node. -/
theorem Value.SharedBorrowLinked.below {v w : Value} {R : PathElems}
    (hv : v.SharedBorrowLinked D Δ Γ' Ω) (hr : Read v R w) : w.SharedBorrowLinked D Δ Γ' Ω :=
  fun hr' => hv (hr.append hr')

/-- The mutable borrows of a raised folded value with a rewritten field are its own or the new
    field's. -/
theorem Value.MutBorrowLinked.raiseField {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} {f' : Value} (hk : k < vs.length)
    (hK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ Γ' Ω)
    (hf : f'.MutBorrowLinked D Δ Γ' Ω) :
    (Value.adt T n false (some (αs, θ₀)) τs' (vs.set k f') ηs ζ φ).MutBorrowLinked D Δ Γ' Ω :=
  fun {Q _ _ _ _ _ _} hr => by
    cases Q with
    | nil => cases Read.det hr (.base rfl rfl)
    | cons e Q =>
        rcases Read.of_replaceFoldedField hk (Read.adt_header (τs := τs) hr)
            (fun _ _ _ _ _ _ _ _ _ h => by cases h) with ⟨Q', hQ'⟩ | ⟨R, hR⟩
        · exact hK hQ'
        · exact hf hR

/-- The shared borrows of a raised folded value with a rewritten field are its own or the new
    field's. -/
theorem Value.SharedBorrowLinked.raiseField {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} {f' : Value} (hk : k < vs.length)
    (hK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ Γ' Ω)
    (hf : f'.SharedBorrowLinked D Δ Γ' Ω) :
    (Value.adt T n false (some (αs, θ₀)) τs' (vs.set k f') ηs ζ φ).SharedBorrowLinked
      D Δ Γ' Ω :=
  fun {Q _ _ _ _ _} hr => by
    cases Q with
    | nil => cases Read.det hr (.base rfl rfl)
    | cons e Q =>
        rcases Read.of_replaceFoldedField hk (Read.adt_header (τs := τs) hr)
            (fun _ _ _ _ _ _ _ _ _ h => by cases h) with ⟨Q', hQ'⟩ | ⟨R, hR⟩
        · exact hK hQ'
        · exact hf hR

/-- The mutable borrows below a ⊥ over a node of `v` are read in `v`. -/
theorem Value.MutBorrowLinked.bot_of_read {v c : Value} {P : PathElems} {τ_b : BC.Ty}
    (hv : v.MutBorrowLinked D Δ Γ' Ω) (hrc : Read v P c) :
    (Value.bot (some c) τ_b).MutBorrowLinked D Δ Γ' Ω := fun hr => by
  obtain ⟨R, hR⟩ := Read.of_botSome hr (fun _ _ h => by cases h)
  exact hv (hrc.append hR)

/-- The shared borrows below a ⊥ over a node of `v` are read in `v`. -/
theorem Value.SharedBorrowLinked.bot_of_read {v c : Value} {P : PathElems} {τ_b : BC.Ty}
    (hv : v.SharedBorrowLinked D Δ Γ' Ω) (hrc : Read v P c) :
    (Value.bot (some c) τ_b).SharedBorrowLinked D Δ Γ' Ω := fun hr => by
  obtain ⟨R, hR⟩ := Read.of_botSome hr (fun _ _ h => by cases h)
  exact hv (hrc.append hR)

/-- The mutable borrows below a VML over a node of `v` are read in `v`. -/
theorem Value.MutBorrowLinked.vml_of_read {v N : Value} {P : PathElems} {ρ ρ' : Lifetime}
    {τ : BC.Ty} {l : List BC.Ty} (hv : v.MutBorrowLinked D Δ Γ' Ω) (hrN : Read v P N) :
    (Value.virtualMutLoan ρ ρ' N τ l).MutBorrowLinked D Δ Γ' Ω := fun hr => by
  obtain ⟨R, hR⟩ := Read.of_virtualMutLoan_wvs hr (fun _ _ _ _ _ he => by cases he)
  exact hv (hrN.append hR)

/-- The shared borrows below a VML over a node of `v` are read in `v`. -/
theorem Value.SharedBorrowLinked.vml_of_read {v N : Value} {P : PathElems} {ρ ρ' : Lifetime}
    {τ : BC.Ty} {l : List BC.Ty} (hv : v.SharedBorrowLinked D Δ Γ' Ω) (hrN : Read v P N) :
    (Value.virtualMutLoan ρ ρ' N τ l).SharedBorrowLinked D Δ Γ' Ω := fun hr => by
  obtain ⟨R, hR⟩ := Read.of_virtualMutLoan_wvs hr (fun _ _ _ _ _ he => by cases he)
  exact hv (hrN.append hR)

/-- The mutable borrows below an ARL over a node of `v` are read in `v`. -/
theorem Value.MutBorrowLinked.arl_of_read {v N : Value} {P : PathElems}
    {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty} (hv : v.MutBorrowLinked D Δ Γ' Ω)
    (hrN : Read v P N) :
    (Value.activatedResLoan α' τ_p' τ_c' β' X N).MutBorrowLinked D Δ Γ' Ω :=
  fun {Q _ _ _ _ _ _} hr => by
    cases Q with
    | nil => cases Read.det hr (.base rfl rfl)
    | cons e Q =>
        obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            exact hv (hrN.append hr')
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- The shared borrows below an ARL over a node of `v` are read in `v`. -/
theorem Value.SharedBorrowLinked.arl_of_read {v N : Value} {P : PathElems}
    {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty} (hv : v.SharedBorrowLinked D Δ Γ' Ω)
    (hrN : Read v P N) :
    (Value.activatedResLoan α' τ_p' τ_c' β' X N).SharedBorrowLinked D Δ Γ' Ω :=
  fun {Q _ _ _ _ _} hr => by
    cases Q with
    | nil => cases Read.det hr (.base rfl rfl)
    | cons e Q =>
        obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            exact hv (hrN.append hr')
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- **A raise keeps the linkage of the mutable borrows**: the new nodes are folds, a ⊥ or a VML,
    whose borrows are read below the source's. -/
theorem Value.RaiseWrap.mutBorrowLinked {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    K.MutBorrowLinked D Δ Γ' Ω → K'.MutBorrowLinked D Δ Γ' Ω := by
  induction h with
  | leafBot hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hf : Value.MutBorrowLinked D Δ Γ' Ω _ := hK.below (Read.adtField_pwc hk)
      apply Value.MutBorrowLinked.raiseField hk hK
      apply hwP.mutBorrowLinked hf
      exact Value.MutBorrowLinked.bot_of_read hf hrc
  | leafVml hk _ _ _ _ _ hrN hwP =>
      intro hK
      have hf : Value.MutBorrowLinked D Δ Γ' Ω _ := hK.below (Read.adtField_pwc hk)
      apply Value.MutBorrowLinked.raiseField hk hK
      apply hwP.mutBorrowLinked hf
      exact Value.MutBorrowLinked.vml_of_read hf hrN
  | leafRes hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hf : Value.MutBorrowLinked D Δ Γ' Ω _ := hK.below (Read.adtField_pwc hk)
      apply Value.MutBorrowLinked.raiseField hk hK
      apply hwP.mutBorrowLinked hf
      exact Value.mutBorrowLinked_sameChildren (fun e => Value.resFlip_childAt e)
        (fun _ _ _ _ _ _ h => by cases h) (hf.below hrc)
  | leafArl hk _ _ _ _ _ hrN hwP =>
      intro hK
      have hf : Value.MutBorrowLinked D Δ Γ' Ω _ := hK.below (Read.adtField_pwc hk)
      apply Value.MutBorrowLinked.raiseField hk hK
      apply hwP.mutBorrowLinked hf
      exact Value.MutBorrowLinked.arl_of_read hf hrN
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ _ ih =>
      intro hK
      have hf : Value.MutBorrowLinked D Δ Γ' Ω _ := hK.below (Read.adtField_pwc hk)
      apply Value.MutBorrowLinked.raiseField hk hK
      apply hwR.mutBorrowLinked hf
      exact ih (hf.below hrK₁)

/-- **A raise keeps the linkage of the shared borrows.** -/
theorem Value.RaiseWrap.sharedBorrowLinked {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    K.SharedBorrowLinked D Δ Γ' Ω → K'.SharedBorrowLinked D Δ Γ' Ω := by
  induction h with
  | leafBot hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hf : Value.SharedBorrowLinked D Δ Γ' Ω _ := hK.below (Read.adtField_pwc hk)
      apply Value.SharedBorrowLinked.raiseField hk hK
      apply hwP.sharedBorrowLinked hf
      exact Value.SharedBorrowLinked.bot_of_read hf hrc
  | leafVml hk _ _ _ _ _ hrN hwP =>
      intro hK
      have hf : Value.SharedBorrowLinked D Δ Γ' Ω _ := hK.below (Read.adtField_pwc hk)
      apply Value.SharedBorrowLinked.raiseField hk hK
      apply hwP.sharedBorrowLinked hf
      exact Value.SharedBorrowLinked.vml_of_read hf hrN
  | leafRes hk _ _ _ _ _ hrc hwP =>
      intro hK
      have hf : Value.SharedBorrowLinked D Δ Γ' Ω _ := hK.below (Read.adtField_pwc hk)
      apply Value.SharedBorrowLinked.raiseField hk hK
      apply hwP.sharedBorrowLinked hf
      exact Value.sharedBorrowLinked_sameChildren (fun e => Value.resFlip_childAt e)
        (fun _ _ _ _ _ h => by cases h) (hf.below hrc)
  | leafArl hk _ _ _ _ _ hrN hwP =>
      intro hK
      have hf : Value.SharedBorrowLinked D Δ Γ' Ω _ := hK.below (Read.adtField_pwc hk)
      apply Value.SharedBorrowLinked.raiseField hk hK
      apply hwP.sharedBorrowLinked hf
      exact Value.SharedBorrowLinked.arl_of_read hf hrN
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ _ ih =>
      intro hK
      have hf : Value.SharedBorrowLinked D Δ Γ' Ω _ := hK.below (Read.adtField_pwc hk)
      apply Value.SharedBorrowLinked.raiseField hk hK
      apply hwR.sharedBorrowLinked hf
      exact ih (hf.below hrK₁)

end Linked

/-- A field step followed by a loan-spine path and a `⊥`-free path is `⊥`-free. -/
theorem Value.LoanSpineAlong.botFree_field {v : Value} {R R' : PathElems}
    (hR : v.LoanSpineAlong false R) (k : Nat) (hb : PathElem.bot ∉ R') :
    PathElem.bot ∉ [PathElem.field k] ++ (R ++ R') := by
  simp only [List.singleton_append, List.mem_cons, reduceCtorEq, false_or, List.mem_append,
    not_or]
  exact ⟨(Value.LoanSpineAlong.foldedSpine _ hR).bot_not_mem', hb⟩

/-- **A raise keeps the dead and contained fold anchors**, given that the nodes read in the source
    along `⊥`-free paths have dead anchors (`hidden_wf`, for the content of a VML leaf). -/
theorem Value.RaiseWrap.anchors {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    (∀ R x, Read K R x → PathElem.bot ∉ R → ∀ Γa : BC.LftCtx, x.AnchorsDead Γa) →
    ∀ {Γa : BC.LftCtx}, (K.AnchorsDead Γa → K'.AnchorsDead Γa) ∧
      (K.AnchorsContained Γa → K'.AnchorsContained Γa) := by
  induction h with
  | leafBot hk _ _ _ _ _ hrc hwP =>
      intro _ Γa
      exact Value.anchors_setField hk (hwP.anchors_of_anchors hrc ⟨fun _ => trivial, id⟩)
  | leafVml hk _ _ _ _ hP hrN hwP =>
      intro hAD Γa
      have hN := hAD _ _ ((Read.adtField_pwc hk).append (hrN.append (.base rfl rfl)))
        (Value.LoanSpineAlong.botFree_field hP _ (List.not_mem_nil))
      exact Value.anchors_setField hk
        (hwP.anchors_of_anchors hrN ⟨fun hd => hd, fun hc' => ⟨hN _, hc'⟩⟩)
  | leafRes hk _ _ _ _ _ hrc hwP =>
      intro _ Γa
      exact Value.anchors_setField hk (hwP.anchors_of_anchors hrc Value.resFlip_anchors)
  | leafArl hk _ _ _ _ _ hrN hwP =>
      intro _ Γa
      exact Value.anchors_setField hk (hwP.anchors_of_anchors hrN ⟨fun hd => hd, fun hc => hc⟩)
  | step hk _ _ _ _ hR hrK₁ _ hwR _ _ _ ih =>
      intro hAD Γa
      exact Value.anchors_setField hk (hwR.anchors_of_anchors hrK₁
        (ih fun R x hr hb => hAD _ x ((Read.adtField_pwc hk).append (hrK₁.append hr))
          (Value.LoanSpineAlong.botFree_field hR _ hb)))

/-- A raise of a folded value with a rewritten field keeps the unreserved loans if the field
    does (folded headers carry no loan). -/
theorem Value.ResKept.raiseField {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} {f' : Value} (hk : k < vs.length)
    (hf : vs[k].ResKept f') :
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).ResKept
      (.adt T n false (some (αs, θ₀)) τs' (vs.set k f') ηs ζ φ) := by
  have h : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).ResKept
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    Write.resKept_of_kept (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl))
      (Read.adtField_pwc hk) hf
  exact h

/-- **A raise keeps the unreserved loans** (a ⊥ or a VML keeps those of its content). -/
theorem Value.RaiseWrap.resKept {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) : K.ResKept K' := by
  induction h with
  | leafBot hk _ _ _ _ _ hrc hwP =>
      exact Value.ResKept.raiseField hk (Write.resKept_of_kept hwP hrc fun r hr' => by
        simpa [Value.resFalseLoans] using hr')
  | leafVml hk _ _ _ _ _ hrN hwP =>
      exact Value.ResKept.raiseField hk (Write.resKept_of_kept hwP hrN fun r hr' => by
        simpa [Value.resFalseLoans] using hr')
  | leafRes hk _ _ _ _ _ hrc hwP =>
      exact Value.ResKept.raiseField hk (Write.resKept_of_kept hwP hrc Value.resFlip_resKept)
  | leafArl hk _ _ _ _ _ hrN hwP =>
      exact Value.ResKept.raiseField hk (Write.resKept_of_kept hwP hrN fun r hr' => by
        simpa [Value.resFalseLoans] using hr')
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ _ ih =>
      exact Value.ResKept.raiseField hk (Write.resKept_of_kept hwR hrK₁ ih)

/-! ### The walk tree of a raise -/

/-- Folded values keep their walk shape across a header raise and a field update. -/
theorem Value.walkShape_raise {T : String} {n : Nat} {h : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat} (hi : i < vs.length) (u : Value) :
    (Value.adt T n false h τs vs ηs ζ φ).WalkShape (.adt T n false h τs' (vs.set i u) ηs ζ φ) where
  child e := by
    cases e with
    | field j =>
        simp only [Value.childAt]
        by_cases hji : j = i
        · subst hji
          simp [hi]
        · simp [List.getElem?_set_ne (Ne.symm hji)]
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt]
  source e := by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- The walk of a raised folded value whose field `i` is walked: the crossed nodes are the fold
    (no hard initial lifetime) and the field walk's, one `field i` down. -/
theorem Value.walkTree_raise {T : String} {n : Nat} {h : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat} {u vi : Value} {Pf : PathElems} {F : Value → Prop}
    (hu : vs[i]? = some u) (t : {t : Value.WalkTreeF F u vi // t.SpineGoodF Pf}) :
    Nonempty {t : Value.WalkTreeF F (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs' (vs.set i vi) ηs ζ φ) // t.SpineGoodF (.field i :: Pf)} := by
  obtain ⟨t, ht⟩ := t
  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
  refine ⟨⟨.node (Value.walkShape_raise hi _) (fun e c c' _ hc hc' => by
    cases e with
    | field j =>
        have hc2 : vs[j]? = some c := hc
        exact if hj : j = i then
          have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
          have hc3 : (vs.set i vi)[j]? = some c' := hc'
          have h2 : vi = c' := Option.some.inj
            ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
          h1 ▸ h2 ▸ t
        else
          have hc3 : (vs.set i vi)[j]? = some c' := hc'
          have h3 : c = c' := Option.some.inj (hc2.symm.trans
            ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
          h3 ▸ .same c
    | var | deref | loan | cycle | bot | ifThenElse =>
        exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node =>
      cases Read.det hx (.base rfl rfl)
      exact .inl (by simp [Value.hardInitLfts])
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
      subst hdc
      cases e₁ with
      | field j =>
          have hc2 : vs[j]? = some c₁ := hc₁
          dsimp only at hcr₁
          by_cases hj : j = i
          · subst hj
            have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
            have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
            have e2 : vi = c₁' := Option.some.inj
              ((List.getElem?_set_self hi).symm.trans hc3)
            subst e1 e2
            rw [dif_pos rfl] at hcr₁
            exact (ht P₁ x hcr₁ hdx).imp_right
              fun ⟨S, hS⟩ => ⟨S, by simp only [List.cons_append, hS]⟩
          · rw [dif_neg hj] at hcr₁
            have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
            have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
              ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
            subst e3
            exact (Value.WalkTreeF.not_crossed_same hcr₁).elim
      | var | deref | loan | cycle | bot | ifThenElse => exact absurd hc₁ (by simp [Value.childAt])

/-- **The walk tree of a raise** (round 42, with fresh endpoints): its crossed nodes lie on the
    written path or have no hard initial lifetime; a VML leaf is a fresh forgettability-source
    endpoint (`Value.WalkTreeF.stopFresh`), given `F` of it (`hF`). -/
theorem Value.RaiseWrap.walkTreeF {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf} {F : Value → Prop}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    (∀ ρ τ_N, lf = .vml ρ τ_N → F (lf.node c)) →
      Nonempty {t : Value.WalkTreeF F K K' // t.SpineGoodF P} := by
  induction h with
  | @leafBot _ _ _ _ _ _ _ _ _ _ _ _ hk _ c _ τ_b _ _ _ _ _ hP hrc hwP =>
      intro _
      have hleaf : Nonempty {t : Value.WalkTreeF F c (.bot (some c) τ_b) // t.SpineGoodF []} :=
        ⟨⟨.wrapBot _ (.same _), fun P' x hcr hx => by
          cases hcr with
          | wrapBot hcr' => exact (Value.WalkTreeF.not_crossed_same hcr').elim
          | wrapBotSelf => exact .inr ⟨[], rfl⟩⟩⟩
      obtain ⟨t⟩ := Value.walkTree_writeAt_spineS hleaf _ hP hrc hwP
      rw [List.append_nil] at t
      exact Value.walkTree_raise (List.getElem?_eq_getElem hk) t
  | @leafVml _ _ _ _ _ _ _ _ _ _ _ _ hk _ N _ ρ τ_N _ _ _ _ hP hrN hwP =>
      intro hF
      have hleaf : Nonempty {t : Value.WalkTreeF F N (.virtualMutLoan ρ ρ N τ_N []) //
          t.SpineGoodF []} :=
        ⟨⟨.stopFresh (.inr ⟨.loan, N, by simp [Value.forgetSourceAt]⟩) (hF ρ τ_N rfl),
          fun _ _ hcr _ => nomatch hcr⟩⟩
      obtain ⟨t⟩ := Value.walkTree_writeAt_spineS hleaf _ hP hrN hwP
      rw [List.append_nil] at t
      exact Value.walkTree_raise (List.getElem?_eq_getElem hk) t
  | leafRes hk _ _ _ _ hP hrc hwP =>
      intro _
      obtain ⟨t⟩ := Value.walkTree_writeAt_spineS Value.resFlip_walkTreeF _ hP hrc hwP
      rw [List.append_nil] at t
      exact Value.walkTree_raise (List.getElem?_eq_getElem hk) t
  | leafArl hk _ _ _ _ hP hrN hwP =>
      intro _
      obtain ⟨t⟩ := Value.walkTree_writeAt_spineS (Value.arl_walkTreeF _ _ _ _ _ _) _ hP hrN hwP
      rw [List.append_nil] at t
      exact Value.walkTree_raise (List.getElem?_eq_getElem hk) t
  | step hk _ _ _ _ hR hrK₁ _ hwR _ _ _ ih =>
      intro hF
      obtain ⟨t₁⟩ := ih hF
      obtain ⟨t⟩ := Value.walkTree_writeAt_spineS ⟨t₁⟩ _ hR hrK₁ hwR
      exact Value.walkTree_raise (List.getElem?_eq_getElem hk) t

/-- `Value.walkTree_raise` with strict positions (round m30, w3). -/
theorem Value.walkTree_raiseS_m30w3 {T : String} {n : Nat} {h : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat} {u vi : Value} {Pf : PathElems} {F : Value → Prop}
    (hu : vs[i]? = some u) (t : {t : Value.WalkTreeF F u vi // t.SpineGoodSF_m29w3 Pf}) :
    Nonempty {t : Value.WalkTreeF F (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs' (vs.set i vi) ηs ζ φ) // t.SpineGoodSF_m29w3 (.field i :: Pf)} := by
  obtain ⟨t, ht⟩ := t
  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hu).1
  refine ⟨⟨.node (Value.walkShape_raise hi _) (fun e c c' _ hc hc' => by
    cases e with
    | field j =>
        have hc2 : vs[j]? = some c := hc
        exact if hj : j = i then
          have h1 : u = c := Option.some.inj (hu.symm.trans (hj ▸ hc2))
          have hc3 : (vs.set i vi)[j]? = some c' := hc'
          have h2 : vi = c' := Option.some.inj
            ((List.getElem?_set_self hi).symm.trans (hj ▸ hc3))
          h1 ▸ h2 ▸ t
        else
          have hc3 : (vs.set i vi)[j]? = some c' := hc'
          have h3 : c = c' := Option.some.inj (hc2.symm.trans
            ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
          h3 ▸ .same c
    | var | deref | loan | cycle | bot | ifThenElse =>
        exact absurd hc (by simp [Value.childAt])), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node =>
      cases Read.det hx (.base rfl rfl)
      exact .inl (by simp [Value.hardInitLfts])
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
      subst hdc
      cases e₁ with
      | field j =>
          have hc2 : vs[j]? = some c₁ := hc₁
          dsimp only at hcr₁
          by_cases hj : j = i
          · subst hj
            have e1 : u = c₁ := Option.some.inj (hu.symm.trans hc2)
            have hc3 : (vs.set j vi)[j]? = some c₁' := hc₁'
            have e2 : vi = c₁' := Option.some.inj
              ((List.getElem?_set_self hi).symm.trans hc3)
            subst e1 e2
            rw [dif_pos rfl] at hcr₁
            exact (ht P₁ x hcr₁ hdx).imp_right
              fun ⟨S, hSne, hS⟩ => ⟨S, hSne, by simp only [List.cons_append, hS]⟩
          · rw [dif_neg hj] at hcr₁
            have hc3 : (vs.set i vi)[j]? = some c₁' := hc₁'
            have e3 : c₁ = c₁' := Option.some.inj (hc2.symm.trans
              ((List.getElem?_set_ne (Ne.symm hj)).symm.trans hc3))
            subst e3
            exact (Value.WalkTreeF.not_crossed_same hcr₁).elim
      | var | deref | loan | cycle | bot | ifThenElse => exact absurd hc₁ (by simp [Value.childAt])

/-- **The strict walk tree of a raise ending in a ⊥ or VML leaf** (round m30, w3): both leaves are
    fresh forgettability-source endpoints (`Value.WalkTreeF.stopFresh`, given `F` of them), so
    every crossed node with a hard lifetime lies at a **strict** prefix of the written path. -/
theorem Value.RaiseWrap.walkTreeFS_m30w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf} {F : Value → Prop}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    (∀ c' τ_b, F (.bot (some c') τ_b)) → (∀ ρ τ_N, lf = .vml ρ τ_N → F (lf.node c)) →
      ((∃ τ_b, lf = .bot τ_b) ∨ ∃ ρ τ_N, lf = .vml ρ τ_N) →
      Nonempty {t : Value.WalkTreeF F K K' // t.SpineGoodSF_m29w3 P} := by
  induction h with
  | @leafBot _ _ _ _ _ _ _ _ _ _ _ _ hk _ c _ τ_b _ _ _ _ _ hP hrc hwP =>
      intro hFb _ _
      have hleaf : Nonempty {t : Value.WalkTreeF F c (.bot (some c) τ_b) //
          t.SpineGoodSF_m29w3 []} :=
        ⟨⟨.stopFresh (.inr ⟨.bot, c, by simp [Value.forgetSourceAt]⟩) (hFb c τ_b),
          fun _ _ hcr _ => nomatch hcr⟩⟩
      obtain ⟨t⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf _ hP hrc hwP
      rw [List.append_nil] at t
      exact Value.walkTree_raiseS_m30w3 (List.getElem?_eq_getElem hk) t
  | @leafVml _ _ _ _ _ _ _ _ _ _ _ _ hk _ N _ ρ τ_N _ _ _ _ hP hrN hwP =>
      intro _ hF _
      have hleaf : Nonempty {t : Value.WalkTreeF F N (.virtualMutLoan ρ ρ N τ_N []) //
          t.SpineGoodSF_m29w3 []} :=
        ⟨⟨.stopFresh (.inr ⟨.loan, N, by simp [Value.forgetSourceAt]⟩) (hF ρ τ_N rfl),
          fun _ _ hcr _ => nomatch hcr⟩⟩
      obtain ⟨t⟩ := Value.walkTree_writeAt_spineSS_m29w3 hleaf _ hP hrN hwP
      rw [List.append_nil] at t
      exact Value.walkTree_raiseS_m30w3 (List.getElem?_eq_getElem hk) t
  | leafRes =>
      intro _ _ hl
      rcases hl with ⟨_, h⟩ | ⟨_, _, h⟩
      · cases h
      · cases h
  | leafArl =>
      intro _ _ hl
      rcases hl with ⟨_, h⟩ | ⟨_, _, h⟩
      · cases h
      · cases h
  | step hk _ _ _ _ hR hrK₁ _ hwR _ _ _ ih =>
      intro hFb hF hl
      obtain ⟨t₁⟩ := ih hFb hF hl
      obtain ⟨t⟩ := Value.walkTree_writeAt_spineSS_m29w3 ⟨t₁⟩ _ hR hrK₁ hwR
      exact Value.walkTree_raiseS_m30w3 (List.getElem?_eq_getElem hk) t

/-- **The walk tree of a raise with a ⊥ leaf** (`Value.RaiseWrap.walkTreeF` with no fresh
    endpoint). -/
theorem Value.RaiseWrap.walkTree {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) (hb : ∃ τ_b, lf = .bot τ_b) :
    Nonempty {t : Value.WalkTree K K' // t.SpineGoodF P} :=
  h.walkTreeF fun ρ τ_N hρ => by
    obtain ⟨τ_b, rfl⟩ := hb
    cases hρ

/-! ### The mutable borrows of a raise -/

/-- Proof-only: **the folds above a pre-state position are kept above its post-state image**: a
    folded value read at a strict prefix `a` of `S₀` in `v`, hiding `ηs`, has a counterpart read in
    `v'` at a strict prefix of `S'`, folded and hiding the same `ηs`. -/
def Value.FoldCorr (v v' : Value) (S₀ S' : PathElems) : Prop :=
  ∀ (a : PathElems) (e : PathElem) (S : PathElems) (Tau : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool),
    S₀ = a ++ e :: S → Read v a (.adt Tau n false αs τs υs ηs ζ φ) →
    ∃ (a' : PathElems) (e' : PathElem) (S'' : PathElems) (αs' : Option AdtHeader)
      (τs' : List BC.Ty) (υs' : List Value) (ζ' : Option Lifetime) (φ' : Bool),
      S' = a' ++ e' :: S'' ∧ Read v' a' (.adt Tau n false αs' τs' υs' ηs ζ' φ')

/-- Proof-only: **the correspondence of the mutable borrows of `v'` with those of `v`** across a
    rewrite along `P`: every mutable borrow of `v'` is one of `v` (same loan, lifetimes and
    promises), with its folds kept above it (`Value.FoldCorr`), and the same content unless it is
    crossed by `P` (then at the same position). -/
def Value.MbCorr (v v' : Value) (P : PathElems) : Prop :=
  ∀ (S' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w' : Value), Read v' S' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    ∃ (S₀ : PathElems) (w : Value), Read v S₀ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      Value.FoldCorr v v' S₀ S' ∧ (w' = w ∨ (S₀ = S' ∧ ∃ P₂, P = S' ++ .deref :: P₂))

/-- A write keeps a fold read at a position the written path does not lie under. -/
theorem Write.fold_kept {v v' nv : Value} {R a : PathElems} (hw : Write v R nv v')
    (hnR : ¬ R <+: a) {Tau : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (ha : Read v a (.adt Tau n false αs τs υs ηs ζ φ)) :
    ∃ υs', Read v' a (.adt Tau n false αs τs υs' ηs ζ φ) := by
  by_cases haR : a <+: R
  · obtain ⟨c, rfl⟩ := haR
    cases c with
    | nil => exact absurd (by simp) hnR
    | cons e₁ rest => exact Write.adt_prefix hw ha
  · exact ⟨υs, (Write.read_disjoint_value hw ⟨hnR, haR⟩).mpr ha⟩

/-- **The leaf of a raise**: a node `nd` whose only child, at `e₀`, is the wrapped node `c` (a ⊥
    or a VML over `c`): the mutable borrows of `nd` are those of `c`, one `e₀` down. -/
theorem Value.MbCorr.leaf {c nd : Value} {e₀ : PathElem} (hc : nd.childAt e₀ = some c)
    (hnd : ∀ e' x, nd.childAt e' = some x → e' = e₀)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nd ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Value.MbCorr c nd [] := by
  intro S' ℓ α₀ α τ_p_0 τ_p w' hx
  cases S' with
  | nil => exact absurd (Read.det hx (.base rfl rfl)) (hmb _ _ _ _ _ _).symm
  | cons e T =>
      obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hx
      have he := hnd e d hd
      rw [← he] at hc
      obtain rfl : c = d := Option.some.inj (hc.symm.trans hd)
      refine ⟨T, w', hdT, fun a e₁ S _ _ _ _ _ _ _ _ hS ha => ?_, .inl rfl⟩
      exact ⟨e :: a, e₁, S, _, _, _, _, _, by rw [hS]; rfl, Read.cons_iff.mpr ⟨c, hc, ha⟩⟩

/-- The mutable borrows of a node with the same children as `c` (neither a mutable borrow nor
    replacing a fold) are `c`'s. -/
theorem Value.MbCorr.sameChildren {c nd : Value} (hch : ∀ e, nd.childAt e = c.childAt e)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nd ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hadt : ∀ T n h τs υs ηs ζ φ, c ≠ .adt T n false h τs υs ηs ζ φ) :
    Value.MbCorr c nd [] := by
  intro S' ℓ α₀ α τ_p_0 τ_p w' hx
  cases S' with
  | nil => exact absurd (Read.det hx (.base rfl rfl)) (hmb _ _ _ _ _ _).symm
  | cons e T =>
      obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hx
      refine ⟨e :: T, w', Read.cons_iff.mpr ⟨d, (hch e) ▸ hd, hdT⟩,
        fun a e₁ S _ _ _ _ _ _ _ _ hS ha => ?_, .inl rfl⟩
      cases a with
      | nil => exact absurd (Read.det ha (.base rfl rfl)) (hadt _ _ _ _ _ _ _ _).symm
      | cons e' a' =>
          obtain ⟨d', hd', ha'⟩ := Read.cons_iff.mp ha
          exact ⟨e' :: a', e₁, S, _, _, _, _, _, hS,
            Read.cons_iff.mpr ⟨d', (hch e').trans hd', ha'⟩⟩

/-- **The mutable borrows across a write along `R` of a node in correspondence.** -/
theorem Value.MbCorr.write {v v' old nv : Value} {R P₁ Pr : PathElems} (hw : Write v R nv v')
    (hr : Read v R old) (hc : Value.MbCorr old nv P₁) (hPr : Pr = R ++ P₁) :
    Value.MbCorr v v' Pr := by
  subst hPr
  intro S' ℓ α₀ α τ_p_0 τ_p w' hx
  rcases write_read_cases hw hx with ⟨hd, hrS⟩ | ⟨suf, rfl, hsuf⟩ |
    ⟨suf, hRS, hne, mid, hmid, hwm⟩
  · refine ⟨S', w', hrS, fun a e S _ _ _ _ _ _ _ _ hS ha => ?_, .inl rfl⟩
    have hnR : ¬ R <+: a := fun h' => hd.1 (h'.trans ⟨e :: S, hS.symm⟩)
    obtain ⟨υs', h'⟩ := Write.fold_kept hw hnR ha
    exact ⟨a, e, S, _, _, _, _, _, hS, h'⟩
  · obtain ⟨S₀', w, hr₀, hf₀, hcase⟩ := hc suf ℓ α₀ α τ_p_0 τ_p w' hsuf
    refine ⟨R ++ S₀', w, hr.append hr₀, fun a e S _ _ _ _ _ _ _ _ hS ha => ?_, ?_⟩
    · rcases List.append_eq_append_iff.mp hS with ⟨a₁, rfl, hS₁⟩ | ⟨c₁, hRa, hS₁⟩
      · obtain ⟨x, hx₁, hx₂⟩ := Read.split ha
        obtain rfl := Read.det hx₁ hr
        obtain ⟨a'', e', S'', _, _, _, _, _, hsuf', hr''⟩ := hf₀ a₁ e S _ _ _ _ _ _ _ _ hS₁ hx₂
        exact ⟨R ++ a'', e', S'', _, _, _, _, _, by rw [hsuf']; simp, hw.readback.append hr''⟩
      · cases c₁ with
        | nil =>
            simp only [List.append_nil] at hRa
            subst hRa
            obtain rfl := Read.det ha hr
            obtain ⟨a'', e', S'', _, _, _, _, _, hsuf', hr''⟩ :=
              hf₀ [] e S _ _ _ _ _ _ _ _ (by simpa using hS₁.symm) (.base rfl rfl)
            exact ⟨R ++ a'', e', S'', _, _, _, _, _, by rw [hsuf']; simp,
              hw.readback.append hr''⟩
        | cons e₁ rest =>
            subst hRa
            obtain ⟨υs', h'⟩ := Write.adt_prefix hw ha
            exact ⟨a, e₁, rest ++ suf, _, _, _, _, _, by simp, h'⟩
    · rcases hcase with rfl | ⟨rfl, P₂, hP⟩
      · exact .inl rfl
      · exact .inr ⟨rfl, P₂, by rw [hP]; simp⟩
  · subst hRS
    cases suf with
    | nil => exact absurd rfl hne
    | cons e₁ rest =>
        cases hwm with
        | derefMutBorrow hv hp ho hw' =>
            subst hv
            simp only [List.cons.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            injection ho with h1 h2 h3 h4 h5 h6
            subst h1 h2 h3 h4 h5 h6
            refine ⟨S', _, hmid, fun a e S _ _ _ _ _ _ _ _ hS ha => ?_,
              .inr ⟨rfl, rest ++ P₁, by simp⟩⟩
            subst hS
            obtain ⟨υs', h'⟩ := Write.adt_prefix (S := S ++ .deref :: rest) (by simpa using hw) ha
            exact ⟨a, e, S, _, _, _, _, _, rfl, h'⟩
        | base hp _ => cases hp
        | var hv | derefBox hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
        | deadMutBorrow hv | deadShrBorrow hv
        | fakeMutLoan hv | bot hv | shrLoan hv | activatedResBorrow hv | resLoan hv
        | activatedResLoan hv | cyclicResLoan hv | fieldTuple hv | fieldAdt hv | fieldVariants hv
        | ifThenElse hv =>
            simp_all

/-- **The mutable borrows of a raised folded value with a rewritten field.** -/
theorem Value.MbCorr.raiseField {T : String} {n : Nat} {h : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} {f' : Value} {Pf : PathElems} (hk : k < vs.length)
    (hc : Value.MbCorr vs[k] f' Pf) :
    Value.MbCorr (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs' (vs.set k f') ηs ζ φ)
      (.field k :: Pf) := by
  have hroot : ∀ (S'' : PathElems) (e : PathElem),
      ∃ (a' : PathElems) (e' : PathElem) (S₁ : PathElems) (αs' : Option AdtHeader)
        (τs₁ : List BC.Ty) (υs' : List Value) (ζ' : Option Lifetime) (φ' : Bool),
        e :: S'' = a' ++ e' :: S₁ ∧
        Read (.adt T n false h τs' (vs.set k f') ηs ζ φ) a'
          (.adt T n false αs' τs₁ υs' ηs ζ' φ') :=
    fun S'' e => ⟨[], e, S'', _, _, _, _, _, rfl, .base rfl rfl⟩
  intro S' ℓ α₀ α τ_p_0 τ_p w' hx
  cases S' with
  | nil => cases Read.det hx (.base rfl rfl)
  | cons e T' =>
      obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hx
      cases e with
      | field j =>
          simp only [Value.childAt] at hd
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem?_set_self hk, Option.some.injEq] at hd
            subst hd
            obtain ⟨S₀, w, hr₀, hf₀, hcase⟩ := hc T' ℓ α₀ α τ_p_0 τ_p w' hdT
            refine ⟨.field j :: S₀, w, (Read.adtField_pwc hk).append hr₀,
              fun a e S _ _ _ _ _ _ _ _ hS ha => ?_, ?_⟩
            · cases a with
              | nil =>
                  cases Read.det ha (.base rfl rfl)
                  exact hroot T' _
              | cons e₀ a₁ =>
                  simp only [List.cons_append, List.cons.injEq] at hS
                  obtain ⟨rfl, hS₁⟩ := hS
                  obtain ⟨d₀, hd₀, hd₀a⟩ := Read.cons_iff.mp ha
                  simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hd₀
                  subst hd₀
                  obtain ⟨a'', e', S'', _, _, _, _, _, hT', hr''⟩ :=
                    hf₀ a₁ e S _ _ _ _ _ _ _ _ hS₁ hd₀a
                  exact ⟨.field j :: a'', e', S'', _, _, _, _, _, by rw [hT']; rfl,
                    Read.cons_iff.mpr ⟨f', by simp [Value.childAt, hk], hr''⟩⟩
            · rcases hcase with rfl | ⟨rfl, P₂, hP⟩
              · exact .inl rfl
              · exact .inr ⟨rfl, P₂, by rw [hP]; rfl⟩
          · rw [List.getElem?_set_ne (Ne.symm hjk)] at hd
            refine ⟨.field j :: T', w', Read.cons_iff.mpr ⟨d, hd, hdT⟩,
              fun a e S _ _ _ _ _ _ _ _ hS ha => ?_, .inl rfl⟩
            cases a with
            | nil =>
                cases Read.det ha (.base rfl rfl)
                exact hroot T' _
            | cons e₀ a₁ =>
                simp only [List.cons_append, List.cons.injEq] at hS
                obtain ⟨rfl, hS₁⟩ := hS
                obtain ⟨d₀, hd₀, hd₀a⟩ := Read.cons_iff.mp ha
                exact ⟨.field j :: a₁, e, S, _, _, _, _, _, by rw [hS₁]; rfl,
                  Read.cons_iff.mpr ⟨d₀, by
                    simp only [Value.childAt, List.getElem?_set_ne (Ne.symm hjk)]
                    exact hd₀, hd₀a⟩⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd

/-- **The mutable borrows of a raise** correspond to those of the source (`Value.MbCorr`). -/
theorem Value.RaiseWrap.mbCorr {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) : Value.MbCorr K K' P := by
  induction h with
  | leafBot hk _ _ _ _ _ hrc hwP =>
      exact Value.MbCorr.raiseField hk (Value.MbCorr.write hwP hrc
        (Value.MbCorr.leaf (e₀ := .bot) rfl
          (fun e' x h => by
            cases e' with
            | bot => rfl
            | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
          (fun _ _ _ _ _ _ h => by cases h)) (List.append_nil _).symm)
  | leafVml hk _ _ _ _ _ hrN hwP =>
      exact Value.MbCorr.raiseField hk (Value.MbCorr.write hwP hrN
        (Value.MbCorr.leaf (e₀ := .loan) rfl
          (fun e' x h => by
            cases e' with
            | loan => rfl
            | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at h)
          (fun _ _ _ _ _ _ h => by cases h)) (List.append_nil _).symm)
  | leafRes hk _ _ _ _ _ hrc hwP =>
      exact Value.MbCorr.raiseField hk (Value.MbCorr.write hwP hrc
        (Value.MbCorr.sameChildren (fun e => Value.resFlip_childAt e)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h))
        (List.append_nil _).symm)
  | leafArl hk _ _ _ _ _ hrN hwP =>
      exact Value.MbCorr.raiseField hk (Value.MbCorr.write hwP hrN
        (Value.MbCorr.leaf (e₀ := .loan) rfl
          (fun e' x h => by
            cases e' with
            | loan => rfl
            | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at h)
          (fun _ _ _ _ _ _ h => by cases h)) (List.append_nil _).symm)
  | step hk _ _ _ _ _ hrK₁ _ hwR _ _ _ ih =>
      exact Value.MbCorr.raiseField hk (Value.MbCorr.write hwR hrK₁ ih rfl)

/-! ### The environment: positions across the rewrite of a folded value -/

theorem Path.ne_append_cons_self_pwc (π : Path) (e : PathElem) (S : PathElems) :
    π ≠ π ++ (e :: S) := by
  intro h
  have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
  have := congrArg List.length h'
  simp at this

/-- A strict prefix of a position is not below it. -/
theorem Path.not_below_of_prefix_pwc {π q : Path} {S : PathElems} (hπ : π = q ++ S) :
    ∀ (e : PathElem) (S' : PathElems), q ≠ π ++ (e :: S') := by
  intro e S' hq
  have := congrArg (fun π : Path => π.projs.length) hq
  subst hπ
  change q.projs.length = (q.projs ++ S ++ e :: S').length at this
  simp only [List.length_append, List.length_cons] at this
  omega

/-- A mutable borrow strictly above a rewritten folded value: its content is rewritten into one
    with the same BC view (the folded value's view is kept). -/
theorem Env.contentAbove_toBC {Ω : Env} {p : Nat} {Q : PathElems} {K K' : Value}
    (hr : EnvRead Ω ⟨p, Q⟩ K) (hto : K'.toBC = K.toBC) {q : Path} {S : PathElems}
    (hπ : (⟨p, Q⟩ : Path) = q ++ S) (hne : S ≠ []) {old : Value} (hold : EnvRead Ω q old)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hwo : Write old S K' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ w, old = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ w'.toBC = w.toBC := by
  obtain ⟨qp, qP⟩ := q
  have hpos : p = qp := congrArg Path.pos hπ
  have hQ : Q = qP ++ S := congrArg Path.projs hπ
  subst hpos hQ
  cases S with
  | nil => exact absurd rfl hne
  | cons e₁ rest =>
      cases hwo with
      | derefMutBorrow hv hp ho hw' =>
          subst hv
          simp only [List.cons.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          injection ho with h1 h2 h3 h4 h5 h6
          subst h1 h2 h3 h4 h5 h6
          refine ⟨_, rfl, ?_⟩
          obtain ⟨m, hm, hmr⟩ := EnvRead.split (π₀ := qP) (π₁ := .deref :: rest) hr
          obtain rfl := EnvRead.det hm hold
          obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hmr
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact Write.toBC_congr hw' hdr hto
      | base hp _ => cases hp
      | var hv | derefBox hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
      | deadMutBorrow hv | deadShrBorrow hv
      | fakeMutLoan hv | bot hv | shrLoan hv | activatedResBorrow hv | resLoan hv
      | activatedResLoan hv | cyclicResLoan hv | fieldTuple hv | fieldAdt hv | fieldVariants hv
        | ifThenElse hv =>
          simp_all

/-- **The pre-wrap `frozen_kill_steps` across the rewrite of a folded value in correspondence**
    (`Value.MbCorr`; the chain twin of `Env.FrozenKillStepsPreWrap.wrapAt`): a borrow below the
    rewritten value is one of the source inside the same folds (same content, or crossed by the
    written path with the crossing fact `hcross`); a borrow above it has a content with the same
    BC view; the others are untouched. -/
theorem Env.FrozenKillStepsPreWrap.chainAt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Nat} {Q P : PathElems} {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {K' : Value} (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ)) (hw : EnvWrite Ω ⟨p, Q⟩ K' Ω')
    (hto : K'.toBC = (Value.adt T n false h τs vs ηs ζ φ).toBC)
    (hcorr : Value.MbCorr (.adt T n false h τs vs ηs ζ φ) K' P)
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read (.adt T n false h τs vs ηs ζ φ) P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read K' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      Env.FksSubject Γ Ω ⟨p, Q⟩ α₀ ∧ ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ α₀ →
      Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p) :
    Env.FrozenKillStepsPreWrap D Δ Γ Ω' := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  rintro q ℓ α₀ α τ_p_0 τ_p w' ⟨hx, hnv, hc, hex⟩
  rw [hK]
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ |
    ⟨S, hπ, hne, old, hold, hwo⟩
  · have hq : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨p, Q⟩ : Path) ++ (e :: S) :=
      fun e S hq => hd.1 (by subst hq; exact ⟨rfl, List.prefix_append _ _⟩)
    have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hw q hq).mpr hv)
    have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hw q hq).mpr hb) hi)
    exact hfks q ℓ α₀ α τ_p_0 τ_p w' ⟨hrE, hnv₀, Env.wrapAt_subject hh hP' hlen rfl hc, hex₀⟩
  · obtain ⟨S₀, w, hr₀, hf₀, hcase⟩ := hcorr S ℓ α₀ α τ_p_0 τ_p w' hS
    have hx₀ : EnvRead Ω ((⟨p, Q⟩ : Path) ++ S₀) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
      EnvRead.append hr hr₀
    have hnv₀ : ¬ Ω.VisiblePath ((⟨p, Q⟩ : Path) ++ S₀) := by
      cases S₀ with
      | nil => cases Read.det hr₀ (.base rfl rfl)
      | cons e T₀ =>
          obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hr₀
          cases e with
          | field j => exact Call.Env.not_visiblePath_field hr j T₀
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
    have hIFH : ∀ β, Ω.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S₀) β →
        Ω'.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S) β := by
      intro β hi
      rcases hi.append_cases hr with hi' | ⟨a, e, S₁, r, hS₀, hra, Tau, n', αs', τs', υs', ηs',
          ζ', φ', rfl, hβ⟩
      · exact ((EnvWrite.insideFoldedHiding_iff hw _
          (Path.ne_append_cons_self_pwc _)).mpr hi').append S
      · obtain ⟨a', e', S'', _, _, _, _, _, hS', hr'⟩ :=
          hf₀ a e S₁ _ _ _ _ _ _ _ _ hS₀ hra
        rw [hS']
        exact Env.InsideFoldedHiding.of_read hw.read_written hr'
          ⟨_, _, _, _, _, _, _, _, rfl, hβ⟩
    have hex₀ : ¬ Ω.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S₀) α₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη) hIFH hi)
    obtain ⟨hl, hkl⟩ := hfks _ ℓ α₀ α τ_p_0 τ_p w
      ⟨hx₀, hnv₀, Env.wrapAt_subject hh hP' hlen rfl hc, hex₀⟩
    rcases hcase with rfl | ⟨rfl, P₂, hP⟩
    · exact ⟨hl, hkl⟩
    · have htr := hcross S₀ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr₀ hS
        ⟨Env.wrapAt_subject (q' := ⟨p, Q⟩) hh hP' hlen rfl hc,
          fun hI => hex₀ (hI.field0_read_m440B hx₀)⟩
      exact ⟨fun h0 => htr _ (BC.Ctx.Le.refl _) (hl h0),
        fun h0 => htr _ (BC.Ctx.Le.kill_self _ _) (hkl h0)⟩
  · obtain ⟨w, rfl, hto'⟩ := Env.contentAbove_toBC hr hto hπ hne hold hwo
    have hq := Path.not_below_of_prefix_pwc hπ
    have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hw q hq).mpr hv)
    have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hw q hq).mpr hb) hi)
    obtain ⟨hl, hkl⟩ :=
      hfks q ℓ α₀ α τ_p_0 τ_p w ⟨hold, hnv₀, Env.wrapAt_subject hh hP' hlen rfl hc, hex₀⟩
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have ht := hl h0
      unfold HasType at ht ⊢
      rw [hto']
      exact ht
    · have ht := hkl h0
      unfold HasType at ht ⊢
      rw [hto']
      exact ht

/-- **The pin premises across the rewrite of a folded value** (the chain twin of
    `Env.EndPinPremises.wrapAt`): a visible mutable borrow is not below the folded value; above it
    its content keeps its BC view. -/
theorem Env.EndPinPremises.chainAt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Nat} {Q : PathElems} {K K' : Value}
    (hpre : Env.EndPinPremises D Δ Γ Ω) (hr : EnvRead Ω ⟨p, Q⟩ K)
    (hw : EnvWrite Ω ⟨p, Q⟩ K' Ω') (hto : K'.toBC = K.toBC)
    (hKv : ∀ e, K'.visibleChildAt e = none)
    (hKmb : ∀ ℓ α₀ α τ_p_0 τ_p w, K' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) :
    Env.EndPinPremises D Δ Γ Ω' := by
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  have hP' : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl fun q => by rw [ha]
  intro q ℓ α₀ τ_p_0 τ_p w' hx hvis hcur hα hnp
  rw [hK]
  have hcur₀ : ¬ Ω.OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rw [hlen] at hcur
    exact hcur
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ |
    ⟨S, hπ, hne, old, hold, hwo⟩
  · have hq : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨p, Q⟩ : Path) ++ (e :: S) :=
      fun e S hq => hd.1 (by subst hq; exact ⟨rfl, List.prefix_append _ _⟩)
    exact hpre hrE ((EnvWrite.visiblePath_iff hw q hq).mp hvis) hcur₀ (hh ▸ hα) (hP' ▸ hnp)
  · exfalso
    cases S with
    | nil => exact hKmb _ _ _ _ _ _ (Read.det hS (.base rfl rfl)).symm
    | cons e T₀ =>
        obtain ⟨x, v, hv, hvisv⟩ := hvis
        obtain ⟨hl, hrd⟩ := hw.read_written
        change Ω'.bindings[p]? = _ at hv
        have hl' : Ω'.lookup p = some v := by simp [Env.lookup, hv]
        obtain rfl := Option.some.inj (hl'.symm.trans hl)
        change v.VisibleAlong (Q ++ e :: T₀) at hvisv
        obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp
          ((Read.visibleAlong_append hrd _).mp hvisv).2
        rw [hKv] at hd
        cases hd
  · obtain ⟨w, rfl, hto'⟩ := Env.contentAbove_toBC hr hto hπ hne hold hwo
    have hq := Path.not_below_of_prefix_pwc hπ
    have hpw := hpre hold ((EnvWrite.visiblePath_iff hw q hq).mp hvis) hcur₀ (hh ▸ hα)
      (hP' ▸ hnp)
    rw [hto']
    exact hpw

/-! ### The carry of a chain step -/

/-- **`Env.fieldWalk_carryO_m30w3` with the field subtyping at the actual loan set** (round
    m141A, W4a; port of m140D's lemma, `Tests/M140DW4Scratch.lean` §1): from
    `Env.fieldRewrite_carryOAt_m140D`; the old lemma is its corollary. -/
theorem Env.fieldWalk_carryOAt_m140D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {Pw : PathElems} {f' : Value}
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: Pw))
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hsubf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet
      vs[k] f')
    (half : vs[k].AllValidLifetimes (Env.hctx Γ Ω) → f'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx}, (vs[k].AnchorsDead Γa → f'.AnchorsDead Γa) ∧
      (vs[k].AnchorsContained Γa → f'.AnchorsContained Γa))
    (hres : vs[k].ResKept f')
    (hmc : Value.MbCorr vs[k] f' Pw)
    (horcF : (Ω.update i out).outFrames ≠ Ω.outFrames → (Ω.update i out).hidden = Ω.hidden →
      Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω →
      Env.OuterRevealedCovered D Δ Γ (Ω.update i out)) :
    Env.PostWalkCarry D Δ Γ Ω (Ω.update i out) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  obtain ⟨hr, hcore, hto, hh, ha, hK, hFT⟩ := Env.fieldRewrite_carryOAt_m140D hinv hk hget
    hQ hrK hwK hwfK hwfK' hsubf half hanc hres horcF
  have hKv : ∀ e, (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).visibleChildAt e
      = none := fun e => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.visibleChildAt]
  have hk2 : k < (vs.set k f').length := by simpa using hk
  obtain ⟨hwff', hfield'⟩ := hwfK'.foldedField hk2
  simp only [List.getElem_set_self] at hwff' hfield'
  have hsubK := (Value.WellFormed.replaceFoldedField_at_m109C hwfK hk
    (fun T_d hT hk' => hfield' T_d hT hk') hwff' hrE.loanSet_subset hsubf).2
  exact ⟨hr, hcore,
    hfks.chainAt hrE hwE (Value.toBC_wrapFoldedField k f') (Value.MbCorr.raiseField hk hmc) hK
      hh ha
      (fun P₁' P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hS =>
        hcr P₁' P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ (.inr (.inr (.inl hS)))),
    hto, hh, ha,
    fun Γ₀ hvf => hvf.write_samePayloads hrE hwE (fun hm => hQ.var_not_mem hm)
      (Call.subtype_varPayloads hsubK),
    fun hpre => hpre.chainAt hrE hwE (Value.toBC_wrapFoldedField k f') hKv
      (fun _ _ _ _ _ _ h => by cases h) hK hh ha, hFT⟩

/-- **`Env.fieldWalk_carryG_m139A` with the field subtyping at the actual loan set** (round
    m141A, W4a; port of m140D's lemma): the carry of the walk's ARL-LIFT step
    (`Env.PostWalkStepAL_m140D.carry`); the old lemma is its corollary. -/
theorem Env.fieldWalk_carryAt_m140D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {Pw : PathElems} {f' : Value}
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: Pw))
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hsubf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet
      vs[k] f')
    (half : vs[k].AllValidLifetimes (Env.hctx Γ Ω) → f'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx}, (vs[k].AnchorsDead Γa → f'.AnchorsDead Γa) ∧
      (vs[k].AnchorsContained Γa → f'.AnchorsContained Γa))
    (hres : vs[k].ResKept f') {F : Value → Prop}
    (hF : Ω.curFrame.bindings.length ≤ i → ∀ u, F u →
      ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (htree : Nonempty {t : Value.WalkTreeF F vs[k] f' // t.SpineGoodF Pw})
    (hmc : Value.MbCorr vs[k] f' Pw)
    (hspine : Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.field k :: Pw)) :
    Env.PostWalkCarry D Δ Γ Ω (Ω.update i out) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have horcF : (Ω.update i out).outFrames ≠ Ω.outFrames → (Ω.update i out).hidden = Ω.hidden →
      Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω →
      Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    obtain ⟨⟨t, ht⟩⟩ := htree
    intro ho hh hK
    refine Env.OuterRevealedCovered.walkF hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
      hctK hKc hwe t (fun P' y hc hy hff a ha => ?_) (hF (Env.curLen_le_of_outFrames_ne ho))
      (fun a => by rw [hh]) hK
    rcases ht P' y hc hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha
      exact absurd ha (Finset.notMem_empty a)
    · exact hspine (Env.curLen_le_of_outFrames_ne ho) (.field k :: P') S y
        (by rw [hS]; rfl)
        (Read.cons_iff.mpr ⟨vs[k], hKc, hy⟩)
        ⟨by simp [Value.forgetSourceAt], fun c' hc' => by
          rw [hKc, Option.some.injEq] at hc'
          subst hc'
          exact hff⟩ a ha
  exact Env.fieldWalk_carryOAt_m140D hinv hfks hk hcr hget hQ hrK hwK hwfK hwfK' hsubf half
    hanc hres hmc horcF

/-- `Env.fieldWalk_carry` with `outer_revealed_covered` after the step given (`horcF`; round m30,
    w3: a ⊥ leaf's tree is strict, `Value.RaiseWrap.walkTreeFS_m30w3`). -/
theorem Env.fieldWalk_carryO_m30w3 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {Pw : PathElems} {f' : Value}
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: Pw))
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' →
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f')
    (half : vs[k].AllValidLifetimes (Env.hctx Γ Ω) → f'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx}, (vs[k].AnchorsDead Γa → f'.AnchorsDead Γa) ∧
      (vs[k].AnchorsContained Γa → f'.AnchorsContained Γa))
    (hres : vs[k].ResKept f')
    (hmc : Value.MbCorr vs[k] f' Pw)
    (horcF : (Ω.update i out).outFrames ≠ Ω.outFrames → (Ω.update i out).hidden = Ω.hidden →
      Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω →
      Env.OuterRevealedCovered D Δ Γ (Ω.update i out)) :
    Env.PostWalkCarry D Δ Γ Ω (Ω.update i out) := by
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) (by simp [Env.lookup, hget]) hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  exact Env.fieldWalk_carryOAt_m140D hinv hfks hk hcr hget hQ hrK hwK hwfK hwfK'
    (hsubf Ω.loanSet hrf.loanSet_subset) half hanc hres hmc horcF

/-- **The carry of a walk step rewriting the field `k` of its anchor along `Pw`** (the common part
    of kinds (C) and (R) of R-WALKCARRY, `reports/bc3-inv-walkcarry.md` §1.1 column (C)):
    `Env.fieldRewrite_carryO` with the field facts (subtyping, validity, linkage, anchors,
    unreserved loans), the `frozen_kill_steps` and pin premises by
    `Env.FrozenKillStepsPreWrap.chainAt` / `Env.EndPinPremises.chainAt` through the correspondence
    of the mutable borrows (`hmc`), the payloads by the subtyping of the anchor.
    `outer_revealed_covered`: along the walk tree of the field (`htree`) by
    `Env.OuterRevealedCovered.walkF`, P37 (b) from `Env.WalkSpineOk`. Round m139A (port of
    `Env.fieldWalk_carryG_m138D`, `Tests/M138DGuardScratch.lean`): the endpoint predicate `F` of the
    walk tree is generic, owed frozen-or-hidden hard initial lifetimes at an outer-frame anchor
    only (`hF`): `Env.OuterRevealedCovered.walkF` is called only when the step changes the outer
    frames. -/
theorem Env.fieldWalk_carryG_m139A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {Pw : PathElems} {f' : Value}
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: Pw))
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' →
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f')
    (half : vs[k].AllValidLifetimes (Env.hctx Γ Ω) → f'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx}, (vs[k].AnchorsDead Γa → f'.AnchorsDead Γa) ∧
      (vs[k].AnchorsContained Γa → f'.AnchorsContained Γa))
    (hres : vs[k].ResKept f') {F : Value → Prop}
    (hF : Ω.curFrame.bindings.length ≤ i → ∀ u, F u →
      ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (htree : Nonempty {t : Value.WalkTreeF F vs[k] f' // t.SpineGoodF Pw})
    (hmc : Value.MbCorr vs[k] f' Pw)
    (hspine : Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.field k :: Pw)) :
    Env.PostWalkCarry D Δ Γ Ω (Ω.update i out) := by
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) (by simp [Env.lookup, hget]) hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  exact Env.fieldWalk_carryAt_m140D hinv hfks hk hcr hget hQ hrK hwK hwfK hwfK'
    (hsubf Ω.loanSet hrf.loanSet_subset) half hanc hres hF htree hmc hspine

/-- **The carry of a walk step rewriting the field `k` of its anchor along `Pw`**
    (`Env.fieldWalk_carryG_m139A` with the unguarded endpoint predicate). -/
theorem Env.fieldWalk_carry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {Pw : PathElems} {f' : Value}
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (.field k :: Pw))
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hwfK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' →
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f')
    (half : vs[k].AllValidLifetimes (Env.hctx Γ Ω) → f'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : ∀ {Γa : BC.LftCtx}, (vs[k].AnchorsDead Γa → f'.AnchorsDead Γa) ∧
      (vs[k].AnchorsContained Γa → f'.AnchorsContained Γa))
    (hres : vs[k].ResKept f')
    (htree : Nonempty {t : Value.WalkTreeF
      (fun u => ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) vs[k] f' // t.SpineGoodF Pw})
    (hmc : Value.MbCorr vs[k] f' Pw)
    (hspine : Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
      (.field k :: Pw)) :
    Env.PostWalkCarry D Δ Γ Ω (Ω.update i out) :=
  Env.fieldWalk_carryG_m139A hinv hfks hk hcr hget hQ hrK hwK hwfK hwfK' hsubf half hanc
    hres (fun _ _ h => h) htree hmc hspine

/-- **The carry of a chain** (kind (C) of R-WALKCARRY, `reports/bc3-inv-walkcarry.md` §1.1 column
    (C)): `Env.fieldWalk_carry` with the field facts of the raise (subtyping, validity — W1 —,
    linkage, anchors, unreserved loans, the correspondence of the mutable borrows
    `Value.RaiseWrap.mbCorr`). `outer_revealed_covered`: along the raise's walk tree
    (`Value.RaiseWrap.walkTreeF`, a VML leaf a fresh endpoint whose `ρ` is frozen or hidden,
    `Env.WalkLeafVmlAt`; round 42, formerly the residue `walkChainVmlOrc`). Round m139A (port of
    `Env.PostWalkStepCG_m138D.carry`, `Tests/M138DAGuardScratch.lean`): the leaf clause is guarded
    to outer frames, the walk tree's endpoint predicate carries the guard. -/
theorem Env.PostWalkStepC.carry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    {L : Value → PathElems → Value.WrapLeaf → Prop} (h : Env.PostWalkStepC D Δ Γ Tr Ω Ω' L) :
    Env.PostWalkCarry D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₁, K₁, K₁', f', c, lf,
    -, hlf, hcr, hget, hQ, hrK, hwK, hwfK, hwfK', hR, hrK₁, hrw, hwR, hspine, rfl⟩ := h
  have hwff := (hwfK.foldedField hk).1
  have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD _ hR (fun h => absurd h Bool.false_ne_true) hwff hrK₁ hwR hΛ'
      fun Λ'' hΛ'' => hrw.subtype hD Λ'' ((Read.loanSet_subset hrK₁).trans (hΛ'.trans hΛ''))
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hAD₁ : ∀ R' y, Read K₁ R' y → PathElem.bot ∉ R' → ∀ Γa : BC.LftCtx, y.AnchorsDead Γa :=
    fun R' y hy hb _ => Read.anchorsDead_of_binding hinv.hiddenWf hmem
      (hrK.append ((Read.adtField_pwc hk).append (hrK₁.append hy)))
      (by
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hQ.bot_not_mem' hm
        · exact Value.LoanSpineAlong.botFree_field hR k hb hm)
  have hFv : ∀ ρ τ_N, lf = .vml ρ τ_N →
      (fun u => Ω.curFrame.bindings.length ≤ i →
        ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) (lf.node c) :=
    fun ρ τ_N hρ hge a ha => by
      subst hρ
      simp only [Value.WrapLeaf.node, Value.hardInitLfts, Finset.mem_singleton] at ha
      subst ha
      exact hlf hge a τ_N rfl
  by_cases hb : ∃ τ_b, lf = .bot τ_b
  · /- a ⊥ leaf (round m30): the strict tree, the spine at its strict prefixes only -/
    obtain ⟨t₁⟩ := hrw.walkTreeFS_m30w3 (F := fun u => Ω.curFrame.bindings.length ≤ i →
      ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
      (fun _ _ _ a ha => by simp [Value.hardInitLfts] at ha) hFv (.inl hb)
    obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spineSS_m29w3 ⟨t₁⟩ R hR hrK₁ hwR
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
        some vs[k] := by simp [Value.childAt, hk]
    refine Env.fieldWalk_carryO_m30w3 hinv hfks hk hcr hget hQ hrK hwK hwfK hwfK' hsubf
      (fun hv => hv.write hwR (hrw.allValid (hv.read hrK₁)))
      (hwR.anchors_of_anchors hrK₁ (hrw.anchors hAD₁)) (Write.resKept_of_kept hwR hrK₁ hrw.resKept)
      (Value.MbCorr.write hwR hrK₁ hrw.mbCorr rfl) fun ho hh hK => ?_
    have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
    refine Env.OuterRevealedCovered.walkF hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
      (by simp [Value.IsContentContainer]) hKc
      (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK)
      t (fun P' y hc hy hff a ha => ?_) (fun _ h => h (Env.curLen_le_of_outFrames_ne ho))
      (fun a => by rw [hh]) hK
    rcases ht P' y hc hy with h0 | ⟨S, hSne, hS⟩
    · rw [h0] at ha
      exact absurd ha (Finset.notMem_empty a)
    · exact hspine.1 (Env.curLen_le_of_outFrames_ne ho) (.field k :: P') S y
        (by rw [hS]; rfl) hSne
        (Read.cons_iff.mpr ⟨vs[k], hKc, hy⟩)
        ⟨by simp [Value.forgetSourceAt], fun c' hc' => by
          rw [hKc, Option.some.injEq] at hc'
          subst hc'
          exact hff⟩ a ha
  · obtain ⟨t₁⟩ := hrw.walkTreeF
      (F := fun u => Ω.curFrame.bindings.length ≤ i →
        ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) hFv
    exact Env.fieldWalk_carryG_m139A hinv hfks hk hcr hget hQ hrK hwK hwfK hwfK' hsubf
      (fun hv => hv.write hwR (hrw.allValid (hv.read hrK₁)))
      (hwR.anchors_of_anchors hrK₁ (hrw.anchors hAD₁)) (Write.resKept_of_kept hwR hrK₁ hrw.resKept)
      (fun hge _ h => h hge)
      (Value.walkTree_writeAt_spineS ⟨t₁⟩ R hR hrK₁ hwR)
      (Value.MbCorr.write hwR hrK₁ hrw.mbCorr rfl)
      (Env.WalkSpineOk.of_split_m30w3 hspine.1 (hspine.2 fun τ h => hb ⟨τ, h⟩))

/-- **The carry of a de-reservation at the anchor** (kind (R), F6″ §9.3.1):
    `Env.fieldWalk_carry` with the leaf's facts — the flip keeps the children, the validity, the
    fold anchors and the unreserved loans, and its walk stops at the `RL(false)`, a
    forgettability source with `RL(true)`'s hard initial lifetime `β₀`. -/
theorem Env.PostWalkStepR.carry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStepR D Δ Γ Tr Ω Ω') :
    Env.PostWalkCarry D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p, v_c, vis,
    β₀, β, τ_f, τs_l, f', hcr, hget, hQ, hrK, hwK, hwfK, hwfK', hP, hrc, hwP, hsub, hspine,
    rfl⟩ := h
  have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true) (hwfK.foldedField hk).1
      hrc hwP hΛ' fun Λ'' hΛ'' => hsub Λ'' (hΛ'.trans hΛ'')
  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS
    (F := fun u => ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    Value.resFlip_walkTreeF P hP hrc hwP
  rw [List.append_nil] at t
  exact Env.fieldWalk_carry hinv hfks hk hcr hget hQ hrK hwK hwfK hwfK' hsubf
    (fun hv => hv.write hwP (Value.resFlip_allValid (hv.read hrc)))
    (hwP.anchors_of_anchors hrc Value.resFlip_anchors)
    (Write.resKept_of_kept hwP hrc Value.resFlip_resKept) ⟨t⟩
    (Value.MbCorr.write hwP hrc
      (Value.MbCorr.sameChildren (fun e => Value.resFlip_childAt e)
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h))
      (List.append_nil _).symm) hspine

/-- **The carry of an ARL wrap at the anchor** (kind (A), F6″ ARL-WRAP): `Env.fieldWalk_carry`
    with the leaf's facts — the ARL's only child is the wrapped node, its anchors are its
    content's, and its walk is `wrapARL`. -/
theorem Env.PostWalkStepA.carry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStepA D Δ Γ Tr Ω Ω') :
    Env.PostWalkCarry D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, α', β', τ_p', τ_c', X,
    f', hcr, hget, hQ, hrK, hwK, hwfK, hwfK', hP, hrN, hwP, hsub, hvl, hspine, -, rfl⟩ := h
  have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true) (hwfK.foldedField hk).1
      hrN hwP hΛ' fun Λ'' hΛ'' => hsub Λ'' (hΛ'.trans hΛ'')
  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS
    (F := fun u => ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (Value.arl_walkTreeF α' τ_p' τ_c' β' X N) P hP hrN hwP
  rw [List.append_nil] at t
  exact Env.fieldWalk_carry hinv hfks hk hcr hget hQ hrK hwK hwfK hwfK' hsubf
    (fun hv => hv.write hwP (Value.arl_allValid hvl (hv.read hrN)))
    (hwP.anchors_of_anchors hrN ⟨fun hd => hd, fun hc => hc⟩)
    (Write.resKept_of_kept hwP hrN fun r hr' => by simpa [Value.resFalseLoans] using hr') ⟨t⟩
    (Value.MbCorr.write hwP hrN
      (Value.MbCorr.leaf (e₀ := .loan) rfl
        (fun e' x h => by
          cases e' with
          | loan => rfl
          | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (fun _ _ _ _ _ _ h => by cases h)) (List.append_nil _).symm) hspine

/-- **The carry of a DEAD-RIGHT-F step** (round m17, w3; the former residue
    `Env.WalkOpen.deadRightCarry`): `Env.fieldWalk_carry` with the step's leaf (LLBCα
    Subtype-MutableBorrow-Dead-Right), the new anchor's well-formedness (`Value.WellFormed.
    replaceFoldedField` with the step's re-check), the dead borrow's validity, linkage and anchors
    through its only child `C`, the walk tree ending at the dead borrow (a forgettability source
    with no hard initial lifetime), the spine's hard lifetimes (frozen or hidden: the relaxed P37 of
    `Env.FoldDeadRightAtFH_m301B`, round m301B), up
    to the crossing fact, which the step's gate gives (`Env.DrStepGated_m20w3`, round m20, option
    (A); round m391A, R-G: the gate's conclusion IS the crossing fact). -/
theorem Env.FoldDeadRightAtFH_m301B.carry_m301B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.FoldDeadRightAtFH_m301B D Δ Γ i Ω Ω')
    (hG : Env.DrStepGated_m20w3 D Δ Γ Tr Ω i Ω') :
    Env.PostWalkCarry D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, hQ, hrK, hwK, hP, hrN, hwP, hhard, hleaf, hxwf, hxal, hre, rfl⟩ := h
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hsubf : ∀ Λ', vs[k].loanSet ⊆ Λ' → Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true) hwff hrN hwP hΛ'
      fun Λ'' _ => hleaf Λ''
  have hwff' : f'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hxwf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt none) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    fun T_d hT hk' => ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) (hfield T_d hT hk').1,
      hre T_d hT hk'⟩
  have hwfK' := (Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty hwff'
    fun Λ' hΛ' => hsubf Λ' (hrf.loanSet_subset.trans hΛ')).1
  have hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) (.field k :: P) := by
    intro P₁f P₂ ℓ' α₀' α' τ₀' τ' w₁ w₂ hPf hr₁ hr₂ hsel G hle hold
    cases P₁f with
    | nil => simp at hPf
    | cons e P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hPf
        obtain ⟨rfl, hPf⟩ := hPf
        obtain ⟨c₁, hc₁, hr₁'⟩ := Read.cons_iff.mp hr₁
        obtain ⟨c₂, hc₂, hr₂'⟩ := Read.cons_iff.mp hr₂
        have hk₂ : k < (vs.set k f').length := by simpa using hk
        simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc₁
        simp only [Value.childAt, List.getElem?_eq_getElem hk₂, List.getElem_set_self,
          Option.some.injEq] at hc₂
        subst hc₁ hc₂
        exact hG x root out Q T n αs θ₀ τs vs ηs φ k hk P f' _ _ hget hrK hwK rfl hrN hwP hP P₁
          P₂ ℓ' α₀' α' τ₀' τ' w₁ w₂ hPf hr₁' hr₂' (.inl hsel) G hle hold
  have hch : ∀ e d, (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).childAt e = some d →
      e = .bot ∧ d = .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro e d hd
    cases e with
    | bot =>
        simp only [Value.childAt, Option.some.injEq] at hd
        exact ⟨rfl, hd.symm⟩
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hd
  have hrd : ∀ {R : PathElems} {y : Value}, Read (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) R y →
      (R = [] ∧ y = .deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) ∨
        ∃ R', Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) R' y := by
    intro R y hr
    cases R with
    | nil => exact .inl ⟨rfl, (Read.det hr (.base rfl rfl))⟩
    | cons e R' =>
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
        obtain ⟨-, rfl⟩ := hch e c hc
        exact .inr ⟨R', hcr⟩
  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS
    (F := fun u => ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (⟨⟨.stopFresh (.inr ⟨.bot, _, rfl⟩) (fun a ha => by simp [Value.hardInitLfts] at ha),
      fun _ _ hcr _ => nomatch hcr⟩⟩ : Nonempty {t : Value.WalkTreeF
        (fun u => ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) // t.SpineGoodF []})
    P hP hrN hwP
  rw [List.append_nil] at t
  have hspine : Env.WalkSpineOk Γ Ω i (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.field k :: P) := by
    intro _ P' S y hPS hy hff a ha
    cases P' with
    | nil =>
        cases Read.det hy (.base rfl rfl)
        simp [Value.hardInitLfts] at ha
    | cons e P'' =>
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hy
        simp only [List.cons_append, List.cons.injEq] at hPS
        obtain ⟨rfl, hPS⟩ := hPS
        have hc' := hc
        simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc
        subst hc
        exact hhard P'' S y hPS hcr (hff.2 _ hc') a ha
  exact Env.fieldWalk_carry hinv hfks hk
    hcr
    hget hQ hrK hwK hwfK hwfK' hsubf
    (fun hv => hv.write hwP hxal)
    (hwP.anchors_of_anchors hrN ⟨fun _ => trivial, fun hc => hc⟩)
    (Write.resKept_of_kept hwP hrN fun r hr' => by simpa [Value.resFalseLoans] using hr') ⟨t⟩
    (Value.MbCorr.write hwP hrN
      (Value.MbCorr.leaf (e₀ := .bot) rfl (fun e' x h => (hch e' x h).1)
        (fun _ _ _ _ _ _ h => by cases h)) (List.append_nil _).symm) hspine

/-- **The carry of a DEAD-RIGHT-F step** (round m17, w3): `Env.FoldDeadRightAtFH_m301B.carry_m301B`
    at the strict step (`Env.FoldDeadRightAt.toFH_m301B`; round m301B: the walk's spine fact
    `Env.WalkSpineOk` asks only "frozen or hidden", so the relaxed P37 suffices). -/
theorem Env.FoldDeadRightAt.carry_m17w3 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.FoldDeadRightAt D Δ Γ i Ω Ω')
    (hG : Env.DrStepGated_m20w3 D Δ Γ Tr Ω i Ω') :
    Env.PostWalkCarry D Δ Γ Ω Ω' :=
  h.toFH_m301B.carry_m301B hinv hfks hG

/-! ### ARL-LIFT (round m141A, W4b; port of m140D §2–§3) -/

/-- The walk tree of the ARL-LIFT node: `wrapSL` at each materialized loan over `wrapARL` over
    the unchanged node; it crosses only the new nodes. -/
theorem Value.arlLift_walkTreeF_m140D {F : Value → Prop} (α' : Option Lifetime)
    (τ_p' τ_c' : BC.Ty) (β' : Option Lifetime) (X : BC.Ty) (N : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      Nonempty {t : Value.WalkTreeF F N
        (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)) // t.SpineGoodF []}
  | [] => Value.arl_walkTreeF α' τ_p' τ_c' β' X N
  | (ℓ, γ) :: L => by
      obtain ⟨⟨t, ht⟩⟩ := Value.arlLift_walkTreeF_m140D (F := F) α' τ_p' τ_c' β' X N L
      refine ⟨⟨.wrapSL ℓ γ t, fun P' x hcr hx => ?_⟩⟩
      cases hcr with
      | wrapSL hcr' => exact ht P' x hcr' hx
      | wrapSLSelf => exact .inr ⟨[], rfl⟩

/-- The mutable borrows of a wrapper with a single child are the child's. -/
theorem Value.MbCorr.wrap_m140D {c w nd : Value} {e₀ : PathElem} (h : Value.MbCorr c w [])
    (hc : nd.childAt e₀ = some w) (hnd : ∀ e' x, nd.childAt e' = some x → e' = e₀)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w', nd ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w') :
    Value.MbCorr c nd [] := by
  intro S' ℓ α₀ α τ_p_0 τ_p w' hx
  cases S' with
  | nil => exact absurd (Read.det hx (.base rfl rfl)) (hmb _ _ _ _ _ _).symm
  | cons e T =>
      obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hx
      have he := hnd e d hd
      rw [← he] at hc
      obtain rfl : w = d := Option.some.inj (hc.symm.trans hd)
      obtain ⟨S₀, w₀, hr₀, hfc, hw₀⟩ := h T ℓ α₀ α τ_p_0 τ_p w' hdT
      refine ⟨S₀, w₀, hr₀, fun a e₁ S Tau n αs τs υs ηs ζ φ hS ha => ?_, ?_⟩
      · obtain ⟨a', e', S'', αs', τs', υs', ζ', φ', hT, ha'⟩ :=
          hfc a e₁ S Tau n αs τs υs ηs ζ φ hS ha
        exact ⟨e :: a', e', S'', αs', τs', υs', ζ', φ', by rw [hT]; rfl,
          Read.cons_iff.mpr ⟨w, hc, ha'⟩⟩
      · rcases hw₀ with hw₀ | ⟨-, P₂, hP₂⟩
        · exact .inl hw₀
        · simp at hP₂

/-- The mutable borrows of the ARL-LIFT node are those of the wrapped node. -/
theorem Value.arlLift_mbCorr_m140D (α' : Option Lifetime) (τ_p' τ_c' : BC.Ty)
    (β' : Option Lifetime) (X : BC.Ty) (N : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      Value.MbCorr N (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)) []
  | [] => Value.MbCorr.leaf (e₀ := .loan) rfl
      (fun e' x h => by
        cases e' with
        | loan => rfl
        | var | deref | bot | cycle | field | ifThenElse =>
            simp [Value.shrWrap_m117C, Value.childAt] at h)
      (fun _ _ _ _ _ _ h => by simp [Value.shrWrap_m117C] at h)
  | (ℓ, γ) :: L => Value.MbCorr.wrap_m140D (e₀ := .loan)
      (Value.arlLift_mbCorr_m140D α' τ_p' τ_c' β' X N L) rfl
      (fun e' x h => by
        cases e' with
        | loan => rfl
        | var | deref | bot | cycle | field | ifThenElse =>
            simp [Value.shrWrap_m117C, Value.childAt] at h)
      (fun _ _ _ _ _ _ h => by simp [Value.shrWrap_m117C] at h)

/-- The wraps change neither the open mutable borrows nor the free live reservations. -/
theorem Value.shrWrap_counts_m140D (L : List (LoanId × Option Lifetime)) (w : Value) :
    (Value.shrWrap_m117C L w).openMbCount = w.openMbCount ∧
      (Value.shrWrap_m117C L w).rlFreeCount = w.rlFreeCount := by
  induction L with
  | nil => exact ⟨rfl, rfl⟩
  | cons p L ih =>
      obtain ⟨ℓ, γ⟩ := p
      simpa [Value.shrWrap_m117C, Value.openMbCount, Value.rlFreeCount] using ih

/-- **The carry of an ARL-LIFT step**: `Env.PostWalkCarry` (the `Reorg`, the FKS-free part of
    `sim_inv`, the pre-wrap `frozen_kill_steps`, the BC view, the hidden lifetimes, the anchors,
    the variable payloads, the pin premises, the outer frames' transport). -/
theorem Env.PostWalkStepAL_m140D.carry {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω') :
    Env.PostWalkCarry D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, L, α', β', τ_p', τ_c',
    X, f', hcr, hget, hQ, hrK, hwK, hwfK, hwfK', hP, hrN, hwP, hleaf, hvl, hLv, hspine, -, -, -,
    rfl, -⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hsubf : Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet
      vs[k] f' :=
    Subtype.write_spine_at_m109C hD P hP (fun h => by cases h) (hwfK.foldedField hk).1 hrN hwP
      hrf.loanSet_subset hleaf
  obtain ⟨t⟩ := Value.walkTree_writeAt_spineS
    (F := fun u => ∀ a ∈ u.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (Value.arlLift_walkTreeF_m140D α' τ_p' τ_c' β' X N L) P hP hrN hwP
  rw [List.append_nil] at t
  exact Env.fieldWalk_carryAt_m140D hinv hfks hk hcr hget hQ hrK hwK hwfK hwfK' hsubf
    (fun hv => hv.write hwP (Value.shrWrap_valid_m121D L hLv
      (Value.arl_allValid hvl (hv.read hrN))))
    (hwP.anchors_of_anchors hrN
      ⟨fun hd => (Value.shrWrap_anchorsDead_m121D _ _ L).mpr hd,
        fun hc => (Value.shrWrap_anchorsContained_m121D _ _ L).mpr hc⟩)
    (Write.resKept_of_kept hwP hrN fun r hr' => by
      rw [Value.shrWrap_resFalseLoans_m121D]
      simpa [Value.resFalseLoans] using hr')
    (fun _ _ h => h) ⟨t⟩
    (Value.MbCorr.write hwP hrN (Value.arlLift_mbCorr_m140D α' τ_p' τ_c' β' X N L)
      (List.append_nil _).symm) hspine

/-- **The kinds of a walk's leaf step** (`Env.PostWalkStepW`): a ⊥ leaf at the anchor (B), a VML
    leaf at the anchor (V), a chain (C), a de-reservation at the anchor (R, F6″) or an ARL wrap
    there (A, round 46). -/
theorem Env.PostWalkStepW.kinds {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepW D Δ Γ Tr Ω Ω') :
    Env.PostWalkStepB D Δ Γ Tr Ω Ω' ∨ Env.PostWalkStepV D Δ Γ Tr Ω Ω' ∨
      Env.PostWalkStepC D Δ Γ Tr Ω Ω' (fun _ _ _ => True) ∨ Env.PostWalkStepR D Δ Γ Tr Ω Ω' ∨
      Env.PostWalkStepA D Δ Γ Tr Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, hQ, hrK,
    hrw, hcr, hleaf, -, hspine, -, -, -, hwK, rfl, -⟩ := h
  cases hrw with
  | leafBot hk _ _ _ hwfK hP hrc hwP _ _ _ hforg hcomp _ hwfK' =>
      refine .inl ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, _, hk, _, c, _, _,
        hcr.field hk, hget, hQ, hrK, hwK, hwfK, hwfK', hP, hrc, hwP, hforg, hcomp,
        fun hge P'' S y hPS hSne hy hff => hspine.1 hge (.field _ :: P'') S y (by rw [hPS]; rfl) hSne
          (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hy⟩)
          ⟨by simp [Value.forgetSourceAt], fun c' hc' => by
            simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc'
            subst hc'
            exact hff⟩, rfl⟩
  | leafVml hk _ _ _ hwfK hP hrN hwP _ hρ hforg hkt hvτ hwfK' =>
      refine .inr (.inl ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, _, hk, _, c, _, _,
        _, hcr.field hk, hget, hQ, hrK, hwK, hwfK, hwfK', hP, hrN, hwP, hρ, hforg, hkt, hvτ, ?_,
        fun hge P'' S y hPS hy hff => (Env.WalkSpineOk.of_split_m30w3 hspine.1
          (hspine.2 fun τ h => by cases h)) hge (.field _ :: P'') S y (by rw [hPS]; rfl)
          (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hy⟩)
          ⟨by simp [Value.forgetSourceAt], fun c' hc' => by
            simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc'
            subst hc'
            exact hff⟩, rfl⟩)
      exact hleaf
  | leafRes hk _ _ _ hwfK hP hrc hwP hsub hwfK' =>
      exact .inr (.inr (.inr (.inl ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, _, hk, _,
        _, _, _, _, _, _, _, _, _, _, _, hcr, hget, hQ, hrK, hwK, hwfK, hwfK', hP, hrc, hwP, hsub,
        (Env.WalkSpineOk.of_split_m30w3 hspine.1 (hspine.2 fun τ h => by cases h)), rfl⟩)))
  | leafArl hk _ _ _ hwfK hP hrN hwP hsub hvl hwfK' hN =>
      exact .inr (.inr (.inr (.inr ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, _, hk, _,
        _, _, _, _, _, _, _, hcr, hget, hQ, hrK, hwK, hwfK, hwfK', hP, hrN, hwP, hsub, hvl,
        (Env.WalkSpineOk.of_split_m30w3 hspine.1 (hspine.2 fun τ h => by cases h)), hN, rfl⟩)))
  | step hk _ _ _ hwfK hR hrK₁ hin hwR hwfK' =>
      refine .inr (.inr (.inl ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, _, hk, _, _, _,
        _, _, c, lf, trivial, ?_, hcr, hget, hQ, hrK, hwK, hwfK, hwfK', hR, hrK₁,
        hin,
        hwR, hspine, rfl⟩))
      intro hge ρ' τ' hρ
      subst hρ
      exact hleaf hge

/-! ### Node lemmas for an activated reserved borrow raised in place -/

/-- The shape of an activated reserved borrow is kept by a raise of its stored current and a
    rewrite of its content. -/
theorem Value.walkShape_arbRaise_m428B {a β : Option Lifetime} {τ_p τ_p' τ_f : BC.Ty}
    {c c' : Value} :
    (Value.activatedResBorrow a τ_p β τ_f c).WalkShape
      (.activatedResBorrow a τ_p' β τ_f c') where
  child e := by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := rfl

/-- The walk tree of a raised activated reserved borrow over its content's walk tree. -/
theorem Value.walkTree_arbRaise_m428B {F : Value → Prop} {a β : Option Lifetime}
    {τ_p τ_p' τ_f : BC.Ty} {c c' : Value} {Pf : PathElems}
    (t : Nonempty {t : Value.WalkTreeF F c c' // t.SpineGoodF Pf}) :
    Nonempty {t : Value.WalkTreeF F (.activatedResBorrow a τ_p β τ_f c)
      (.activatedResBorrow a τ_p' β τ_f c') // t.SpineGoodF (.loan :: Pf)} := by
  obtain ⟨t⟩ := t
  refine Value.walkTreeF_single Value.walkShape_arbRaise_m428B (fun e' x h => ?_)
    (fun e' x h => ?_) t
  · cases e' with
    | loan => exact ⟨rfl, by simpa [Value.childAt, eq_comm] using h⟩
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  · cases e' with
    | loan => exact ⟨rfl, by simpa [Value.childAt, eq_comm] using h⟩
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h

/-- **The mutable borrows across a change of the root keeping its children** (neither root a
    mutable borrow nor a fold). -/
theorem Value.MbCorr.congrRight_m428B {v v₁ v₂ : Value} {P : PathElems}
    (h : Value.MbCorr v v₁ P) (hch : ∀ e, v₂.childAt e = v₁.childAt e)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, v₂ ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hadt : ∀ T n h τs υs ηs ζ φ, v₁ ≠ .adt T n false h τs υs ηs ζ φ) :
    Value.MbCorr v v₂ P := by
  intro S' ℓ α₀ α τ_p_0 τ_p w' hx
  cases S' with
  | nil => exact absurd (Read.det hx (.base rfl rfl)) (hmb _ _ _ _ _ _).symm
  | cons e T =>
      obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hx
      obtain ⟨S₀, w, hr₀, hf₀, hcase⟩ :=
        h (e :: T) ℓ α₀ α τ_p_0 τ_p w' (Read.cons_iff.mpr ⟨d, (hch e).symm.trans hd, hdT⟩)
      refine ⟨S₀, w, hr₀, fun a e₁ S Tau n αs τs υs ηs ζ φ hS ha => ?_, hcase⟩
      obtain ⟨a', e', S'', αs', τs', υs', ζ', φ', hS', ha'⟩ :=
        hf₀ a e₁ S Tau n αs τs υs ηs ζ φ hS ha
      cases a' with
      | nil => exact absurd (Read.det ha' (.base rfl rfl)) (hadt _ _ _ _ _ _ _ _).symm
      | cons e₂ a'' =>
          obtain ⟨d', hd', ha''⟩ := Read.cons_iff.mp ha'
          exact ⟨e₂ :: a'', e', S'', αs', τs', υs', ζ', φ', hS',
            Read.cons_iff.mpr ⟨d', (hch e₂).trans hd', ha''⟩⟩

/-- The mutable borrows of a raised activated reserved borrow correspond to the old ones. -/
theorem Value.MbCorr.arbRaise_m428B {a β : Option Lifetime} {τ_p τ_p' τ_f : BC.Ty}
    {c c' : Value} {Pf : PathElems} (hc : Value.MbCorr c c' Pf) :
    Value.MbCorr (.activatedResBorrow a τ_p β τ_f c) (.activatedResBorrow a τ_p' β τ_f c')
      (.loan :: Pf) :=
  Value.MbCorr.congrRight_m428B (v₁ := .activatedResBorrow a τ_p β τ_f c')
    (Value.MbCorr.write (.activatedResBorrow rfl rfl rfl (.base rfl rfl))
      (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩) hc rfl)
    (fun e => by cases e <;> rfl) (fun _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ h => by cases h)

/-- The mutable borrows of an activated reserved borrow with re-chosen stored types (current and
    future) correspond to the old ones (round m543A: `Value.MbCorr.arbRaise_m428B` with the future
    re-chosen too). -/
theorem Value.MbCorr.arbRaiseF_m543A {a β : Option Lifetime} {τ_p τ_p' τ_f τ_f' : BC.Ty}
    {c c' : Value} {Pf : PathElems} (hc : Value.MbCorr c c' Pf) :
    Value.MbCorr (.activatedResBorrow a τ_p β τ_f c) (.activatedResBorrow a τ_p' β τ_f' c')
      (.loan :: Pf) :=
  Value.MbCorr.congrRight_m428B (v₁ := .activatedResBorrow a τ_p β τ_f c')
    (Value.MbCorr.write (.activatedResBorrow rfl rfl rfl (.base rfl rfl))
      (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩) hc rfl)
    (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)

/-- **The mutable borrows of a reservation leaf of a raise chain** (round m543A) are those of the
    reservation it replaces: a VML has it as its only child (at `loan`), a DEMOTE has its
    children. -/
theorem Value.MbCorr.arbLeafA_m543A {d C : Value} (h : Value.ArbLeafAOf_m543A d C) :
    Value.MbCorr C d [] := by
  rcases h with ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
  · exact Value.MbCorr.leaf (e₀ := .loan) rfl
      (fun e' x h => by
        cases e' with
        | loan => rfl
        | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at h)
      (fun _ _ _ _ _ _ h => by cases h)
  · exact Value.MbCorr.sameChildren (fun e => Value.childAt_dresKept_m339A (α := α) (vis := vis) e)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)

/-! ### RAISE-DR (round m391A, R-DR1; port of m385I / m387C's scratch; round m428B: activated
    reserved borrows in the chain) -/

namespace Value.RaiseDR_m385I

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {K K' C : Value} {P : PathElems}

/-- **RAISE-DR is an LLBCα subtyping** (Subtype-Adt at each raised fold, Subtype-ActivatedReservedBorrow
    at each raised activated reserved borrow; the field / content by `Subtype.write_spine` over the
    leaf's Subtype-MutableBorrow-Dead-Right or the inner raise): the step is a legal LLBCα
    Reorg-Subtype of the anchor. -/
theorem subtype (hD : D.WellFormed) (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    ∀ Λ, K.loanSet ⊆ Λ → Subtype D Δ Γ Α Λ K K' := by
  induction h with
  | leafDR hk hhdr hcmp _ hwfK hP hrN hwP hsub _ hwfK' =>
      intro Λ hΛ
      exact Value.WellFormed.raiseField_subtype hk hwfK hwfK' hhdr hcmp fun Λ' hΛ' =>
        Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true)
          (hwfK.foldedField hk).1 hrN hwP
          ((Value.loanSet_field_subset hk).trans (hΛ.trans hΛ'))
          fun Λ'' _ => hsub Λ''
  | step hk hhdr hcmp _ hwfK hR hrK₁ _ hwR hwfK' ih =>
      intro Λ hΛ
      exact Value.WellFormed.raiseField_subtype hk hwfK hwfK' hhdr hcmp fun Λ' hΛ' =>
        Subtype.write_spine hD _ hR (fun h => absurd h Bool.false_ne_true)
          (hwfK.foldedField hk).1 hrK₁ hwR
          ((Value.loanSet_field_subset hk).trans (hΛ.trans hΛ'))
          fun Λ'' hΛ'' => ih Λ'' ((Read.loanSet_subset hrK₁).trans
            ((Value.loanSet_field_subset hk).trans (hΛ.trans (hΛ'.trans hΛ''))))
  | arbLeaf hres _ hwfK hP hrN hwP hsub _ hwfK' =>
      intro Λ hΛ
      obtain ⟨-, hwfc, -⟩ := hwfK
      obtain ⟨-, -, hre⟩ := hwfK'
      refine .activatedResBorrow rfl rfl hres ?_ hre
      exact Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true) hwfc hrN hwP
        (by simpa [Value.loanSet, Value.loans] using hΛ) fun Λ' _ => hsub Λ'
  | @arbStep _ _ _ _ _ _ c _ _ _ _ _ _ hres _ hwfK hR hrK₁ _ hwR hwfK' ih =>
      intro Λ hΛ
      obtain ⟨-, hwfc, -⟩ := hwfK
      obtain ⟨-, -, hre⟩ := hwfK'
      have hΛc : c.loanSet ⊆ Λ := by simpa [Value.loanSet, Value.loans] using hΛ
      refine .activatedResBorrow rfl rfl hres ?_ hre
      exact Subtype.write_spine hD _ hR (fun h => absurd h Bool.false_ne_true) hwfc hrK₁ hwR
        hΛc fun Λ' hΛ' => ih Λ' ((Read.loanSet_subset hrK₁).trans (hΛc.trans hΛ'))
  | arbLeafA hres _ _ hwfK hP hrN _ hwP hsub _ hwfK' =>
      intro Λ hΛ
      obtain ⟨-, hwfc, -⟩ := hwfK
      obtain ⟨-, -, hre⟩ := hwfK'
      refine .activatedResBorrow rfl rfl hres ?_ hre
      exact Subtype.write_spine hD _ hP (fun h => absurd h Bool.false_ne_true) hwfc hrN hwP
        (by simpa [Value.loanSet, Value.loans] using hΛ) fun Λ' _ => hsub Λ'

/-- **RAISE-DR keeps the unreserved loans.** -/
theorem resKept (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) : K.ResKept K' := by
  induction h with
  | leafDR hk _ _ _ _ _ hrN hwP =>
      exact Value.ResKept.raiseField hk (Write.resKept_of_kept hwP hrN fun r hr' => by
        simpa [Value.resFalseLoans] using hr')
  | step hk _ _ _ _ _ hrK₁ _ hwR _ ih =>
      exact Value.ResKept.raiseField hk (Write.resKept_of_kept hwR hrK₁ ih)
  | arbLeaf _ _ _ _ hrN hwP =>
      have hc := Write.resKept_of_kept hwP hrN fun r hr' => by
        simpa [Value.resFalseLoans] using hr'
      intro r hr
      simpa [Value.resFalseLoans] using hc r (by simpa [Value.resFalseLoans] using hr)
  | arbStep _ _ _ _ hrK₁ _ hwR _ ih =>
      have hc := Write.resKept_of_kept hwR hrK₁ ih
      intro r hr
      simpa [Value.resFalseLoans] using hc r (by simpa [Value.resFalseLoans] using hr)
  | arbLeafA _ _ _ _ _ hrN hleaf hwP =>
      have hc := Write.resKept_of_kept hwP hrN
        (hleaf.actLeaf (D := D) (Δ := Δ) (Γh := Γ)).resKept
      intro r hr
      simpa [Value.resFalseLoans] using hc r (by simpa [Value.resFalseLoans] using hr)

/- Round m543A: the RAISE-DR walk tree `Value.RaiseDR_m385I.walkTreeF` (round m391A) is DELETED: it
   had no reader since round m428B (the carry is the anchor-generic `Env.anchorRewrite_carryCur_m428B`),
   and it is false for `arbLeafA`'s VML leaf, a fresh endpoint whose hard initial lifetime `ρ` an
   arbitrary guard `G` need not accept. -/

/-- **The mutable borrows of RAISE-DR** correspond to those of the source. -/
theorem mbCorr (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) : Value.MbCorr K K' P := by
  induction h with
  | leafDR hk _ _ _ _ _ hrN hwP =>
      exact Value.MbCorr.raiseField hk (Value.MbCorr.write hwP hrN
        (Value.MbCorr.leaf (e₀ := .bot) rfl
          (fun e' x h => by
            cases e' with
            | bot => rfl
            | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
          (fun _ _ _ _ _ _ h => by cases h)) (List.append_nil _).symm)
  | step hk _ _ _ _ _ hrK₁ _ hwR _ ih =>
      exact Value.MbCorr.raiseField hk (Value.MbCorr.write hwR hrK₁ ih rfl)
  | arbLeaf _ _ _ _ hrN hwP =>
      exact Value.MbCorr.arbRaise_m428B (Value.MbCorr.write hwP hrN
        (Value.MbCorr.leaf (e₀ := .bot) rfl
          (fun e' x h => by
            cases e' with
            | bot => rfl
            | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
          (fun _ _ _ _ _ _ h => by cases h)) (List.append_nil _).symm)
  | arbStep _ _ _ _ hrK₁ _ hwR _ ih =>
      exact Value.MbCorr.arbRaise_m428B (Value.MbCorr.write hwR hrK₁ ih rfl)
  | arbLeafA _ _ _ _ _ hrN hleaf hwP =>
      exact Value.MbCorr.arbRaiseF_m543A (Value.MbCorr.write hwP hrN (Value.MbCorr.arbLeafA_m543A hleaf)
        (List.append_nil _).symm)

end Value.RaiseDR_m385I

/-! ### The anchor-generic current-frame carry (round m428B) -/

/-- **No visible path goes below a node without visible children.** -/
theorem Env.not_visiblePath_below_m428B {E : Env} {p : Nat} {Q : PathElems} {K : Value}
    (hr : EnvRead E ⟨p, Q⟩ K) (hKv : ∀ e, K.visibleChildAt e = none) (e : PathElem)
    (R : PathElems) : ¬ E.VisiblePath ⟨p, Q ++ e :: R⟩ := by
  rintro ⟨x, v, hv, hvis⟩
  obtain ⟨hl, hrd⟩ := hr
  change E.bindings[p]? = _ at hv
  have hl' : E.lookup p = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  have h' := ((Read.visibleAlong_append hrd _).mp hvis).2
  obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h'
  rw [hKv e] at hc
  cases hc

/-- **The pre-wrap `frozen_kill_steps` across the rewrite of a node without visible children**
    (`Env.FrozenKillStepsPreWrap.chainAt` for any such anchor: a fold or an activated reserved
    borrow). -/
theorem Env.FrozenKillStepsPreWrap.chainAtG_m428B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : Nat} {Q P : PathElems} {K K' : Value} (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hr : EnvRead Ω ⟨p, Q⟩ K) (hKv : ∀ e, K.visibleChildAt e = none)
    (hw : EnvWrite Ω ⟨p, Q⟩ K' Ω')
    (hto : K'.toBC = K.toBC) (hcorr : Value.MbCorr K K' P)
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors)
    (hcross : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w w' : Value), P = P₁ ++ .deref :: P₂ →
      Read K P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read K' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      Env.FksSubject Γ Ω ⟨p, Q⟩ α₀ ∧ ¬ Ω.InsideFoldedHidingChain ⟨p, Q ++ [.field 0]⟩ α₀ →
      Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p) :
    Env.FrozenKillStepsPreWrap D Δ Γ Ω' := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  rintro q ℓ α₀ α τ_p_0 τ_p w' ⟨hx, hnv, hc, hex⟩
  rw [hK]
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ |
    ⟨S, hπ, hne, old, hold, hwo⟩
  · have hq : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨p, Q⟩ : Path) ++ (e :: S) :=
      fun e S hq => hd.1 (by subst hq; exact ⟨rfl, List.prefix_append _ _⟩)
    have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hw q hq).mpr hv)
    have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hw q hq).mpr hb) hi)
    exact hfks q ℓ α₀ α τ_p_0 τ_p w' ⟨hrE, hnv₀, Env.wrapAt_subject hh hP' hlen rfl hc, hex₀⟩
  · obtain ⟨S₀, w, hr₀, hf₀, hcase⟩ := hcorr S ℓ α₀ α τ_p_0 τ_p w' hS
    have hx₀ : EnvRead Ω ((⟨p, Q⟩ : Path) ++ S₀) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
      EnvRead.append hr hr₀
    have hnv₀ : ¬ Ω.VisiblePath ((⟨p, Q⟩ : Path) ++ S₀) := by
      cases S₀ with
      | nil =>
          obtain rfl := Read.det hr₀ (.base rfl rfl)
          have h := hKv .deref
          simp [Value.visibleChildAt] at h
      | cons e T₀ => exact Env.not_visiblePath_below_m428B hr hKv e T₀
    have hIFH : ∀ β, Ω.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S₀) β →
        Ω'.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S) β := by
      intro β hi
      rcases hi.append_cases hr with hi' | ⟨a, e, S₁, r, hS₀, hra, Tau, n', αs', τs', υs', ηs',
          ζ', φ', rfl, hβ⟩
      · exact ((EnvWrite.insideFoldedHiding_iff hw _
          (Path.ne_append_cons_self_pwc _)).mpr hi').append S
      · obtain ⟨a', e', S'', _, _, _, _, _, hS', hr'⟩ :=
          hf₀ a e S₁ _ _ _ _ _ _ _ _ hS₀ hra
        rw [hS']
        exact Env.InsideFoldedHiding.of_read hw.read_written hr'
          ⟨_, _, _, _, _, _, _, _, rfl, hβ⟩
    have hex₀ : ¬ Ω.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S₀) α₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη) hIFH hi)
    obtain ⟨hl, hkl⟩ := hfks _ ℓ α₀ α τ_p_0 τ_p w
      ⟨hx₀, hnv₀, Env.wrapAt_subject hh hP' hlen rfl hc, hex₀⟩
    rcases hcase with rfl | ⟨rfl, P₂, hP⟩
    · exact ⟨hl, hkl⟩
    · have htr := hcross S₀ P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr₀ hS
        ⟨Env.wrapAt_subject (q' := ⟨p, Q⟩) hh hP' hlen rfl hc,
          fun hI => hex₀ (hI.field0_read_m440B hx₀)⟩
      exact ⟨fun h0 => htr _ (BC.Ctx.Le.refl _) (hl h0),
        fun h0 => htr _ (BC.Ctx.Le.kill_self _ _) (hkl h0)⟩
  · obtain ⟨w, rfl, hto'⟩ := Env.contentAbove_toBC hr hto hπ hne hold hwo
    have hq := Path.not_below_of_prefix_pwc hπ
    have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hw q hq).mpr hv)
    have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hw q hq).mpr hb) hi)
    obtain ⟨hl, hkl⟩ :=
      hfks q ℓ α₀ α τ_p_0 τ_p w ⟨hold, hnv₀, Env.wrapAt_subject hh hP' hlen rfl hc, hex₀⟩
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have ht := hl h0
      unfold HasType at ht ⊢
      rw [hto']
      exact ht
    · have ht := hkl h0
      unfold HasType at ht ⊢
      rw [hto']
      exact ht

/-! ### Round m605B: the FF-NORM step kind (`Env.PostWalkStepFF_m605B`) — writes and the carry -/

/-- **A mutable borrow after a fold-field rewrite, back in the source** (round m605B; m590A's
    `EnvWrite.ffNorm_mb_back_m590A` at any hidden list and anchor): strictly below the written fold
    it is a borrow of the old fields at the same position with the same header whose content
    typings transfer (`Value.LeafRel_m531A` of the fields); elsewhere it is the source's, its content
    keeping its BC view (the fold keeps its BC view). -/
theorem EnvWrite.ffH_mbBack_m605B {Δ : TyVarCtx} {Γh : BC.LftCtx} {E E' : Env} {π : Path}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hh : Value.LeafRel_m531A D Δ Γh (.tuple vs) (.tuple vs'))
    (hr : EnvRead E π (.adt T n false hd τs vs ηs ζ φ))
    (hw : EnvWrite E π (.adt T n false hd τs vs' ηs ζ φ) E')
    {q : Path} {ℓ' : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p' : BC.Ty}
    {w' : Value} (hx : EnvRead E' q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w')) :
    (∃ (e : PathElem) (R' : PathElems), q = π ++ (e :: R') ∧ ∃ w₀,
      EnvRead E (π ++ (e :: R')) (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w₀) ∧
      ∀ (o : Option Lifetime) (τ : BC.Ty), (HasType D Δ Γh ∅ w₀ τ → HasType D Δ Γh ∅ w' τ) ∧
        (HasType D Δ (Γh.killOpt o) ∅ w₀ τ → HasType D Δ (Γh.killOpt o) ∅ w' τ)) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
      ∃ w, EnvRead E q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w) ∧ w'.toBC = w.toBC) := by
  rcases EnvWrite.read_cases hw hx with ⟨hd', hrE⟩ | ⟨S, rfl, hS⟩ |
    ⟨S, hπ, hne, old, hold, hwo⟩
  · refine .inr ⟨fun e S hq => hd'.1 ?_, w', hrE, rfl⟩
    subst hq
    exact ⟨rfl, List.prefix_append _ _⟩
  · cases S with
    | nil => cases hS.det (.base rfl rfl)
    | cons e R' =>
        obtain ⟨w₀, hw₀, htr⟩ := hh.mb (e :: R') ℓ' α₀ α τ_p_0 τ_p' w'
          (Value.read_adt_tuple_m605B.mp hS)
        refine .inl ⟨e, R', rfl, w₀, ?_, htr⟩
        obtain ⟨p, P⟩ := π
        exact EnvRead.append hr (Value.read_adt_tuple_m605B.mpr hw₀)
  · obtain ⟨p, P⟩ := π
    obtain ⟨w, rfl, hto'⟩ := Env.contentAbove_toBC hr Value.toBC_adtFolded_m605B hπ hne hold hwo
    exact .inr ⟨fun e S hq => Path.not_below_of_prefix_pwc hπ e S hq, w, hold, hto'⟩

/-- **A fold hiding a chain above a position strictly below the written fold is kept** (round
    m605B; m590A's `EnvWrite.ffNorm_hidingChain_fwd_m590A` at any hidden list and anchor): the
    written fold keeps its hidden list, the folds below it hiding a lifetime are kept by the fields'
    interface (`Value.LeafRel_m531A.hide`), the folds above it by the write's spine. -/
theorem EnvWrite.ffH_hidingChain_fwd_m605B {Δ : TyVarCtx} {Γh : BC.LftCtx} {E E' : Env}
    {π : Path} {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs vs' : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hh : Value.LeafRel_m531A D Δ Γh (.tuple vs) (.tuple vs'))
    (hr : EnvRead E π (.adt T n false hd τs vs ηs ζ φ))
    (hw : EnvWrite E π (.adt T n false hd τs vs' ηs ζ φ) E')
    (hch : ∀ a, Env.chain E a = Env.chain E' a) {e : PathElem} {R' : PathElems} {α₀ : Lifetime}
    (hi : E.InsideFoldedHidingChain (π ++ (e :: R')) α₀) :
    E'.InsideFoldedHidingChain (π ++ (e :: R')) α₀ := by
  obtain ⟨b, v, hb, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
  obtain ⟨hl, hwv, rfl⟩ := hw
  rename_i root out
  have hl' : E.lookup π.pos = some v := by
    change E.bindings[π.pos]? = _ at hb
    simp [Env.lookup, hb]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  have hrd : Read v π.projs (.adt T n false hd τs vs ηs ζ φ) := by
    cases hr with
    | base hl₂ hr₂ =>
        rw [hl] at hl₂
        cases hl₂
        exact hr₂
  have hin' : out.InsideFoldedHidingIn α₀ (Env.chain E α₀) (π.projs ++ e :: R') := by
    refine Value.InsideFoldedHidingIn.back_ext_m119D hwv hrd (fun hK => ?_) hin
    obtain ⟨Q_f, e₁, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hQ, hrf, hη⟩ := hK
    cases Q_f with
    | nil =>
        /- the written fold itself hides: the same hiding after the rewrite -/
        cases hrf.det (.base rfl rfl)
        exact ⟨[], e₁, S, T, n, hd, τs, vs', ηs, ζ, φ, hQ, .base rfl rfl, hη⟩
    | cons e₂ Q_f =>
        have hne : ηs₁ ≠ [] := by
          rintro rfl
          rcases hη with hη | ⟨η, hη, -⟩
          · cases hη
          · cases hη
        exact ⟨e₂ :: Q_f, e₁, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hQ,
          Value.read_adt_tuple_m605B.mpr (hh.hide (e₂ :: Q_f) Tau n₁ αs₁ τs₁ υs₁ ηs₁ ζ₁ φ₁
            (Value.read_adt_tuple_m605B.mp hrf) hne), hη⟩
  refine Env.insideFoldedHidingChain_iff_value.mpr ⟨b, out, ?_, ?_⟩
  · change (E.update π.pos out).bindings[π.pos]? = _
    rw [Env.bindings_update E π.pos out hb]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hb).1
  · rw [← hch α₀]
    exact hin'

/-- **The pre-wrap `frozen_kill_steps` across a fold-field rewrite** (round m605B, FF-NORM): a borrow
    strictly below the written fold is one of the old fields at the same position whose content
    typings transfer (`EnvWrite.ffH_mbBack_m605B`), not visible, with its folds hiding a chain kept
    (`EnvWrite.ffH_hidingChain_fwd_m605B`); a borrow elsewhere is the source's at a kept position,
    its content keeping its BC view. -/
theorem Env.FrozenKillStepsPreWrap.ffWrite_m605B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs vs' : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hlr : Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) (.tuple vs) (.tuple vs'))
    (hr : EnvRead Ω π (.adt T n false hd τs vs ηs ζ φ))
    (hw : EnvWrite Ω π (.adt T n false hd τs vs' ηs ζ φ) Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FrozenKillStepsPreWrap D Δ Γ Ω' := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hw
    rfl
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha]) hu
  rintro q ℓ α₀ α τ_p_0 τ_p w' ⟨hx, hnv, hc, hex⟩
  rw [hK]
  rcases EnvWrite.ffH_mbBack_m605B hlr hr hw hx with ⟨e, R', rfl, w₀, hx₀, htr⟩ |
    ⟨hq, w₀, hx₀, hto⟩
  · obtain ⟨p, P⟩ := π
    have hnv₀ : ¬ Ω.VisiblePath ((⟨p, P⟩ : Path) ++ (e :: R')) :=
      Env.not_visiblePath_below_m428B hr Value.visibleChildAt_fold_m605B e R'
    have hex₀ : ¬ Ω.InsideFoldedHidingChain ((⟨p, P⟩ : Path) ++ (e :: R')) α₀ := fun hi =>
      hex (EnvWrite.ffH_hidingChain_fwd_m605B hlr hr hw hch hi)
    obtain ⟨hl, hkl⟩ := hfks _ ℓ α₀ α τ_p_0 τ_p w₀
      ⟨hx₀, hnv₀, Env.wrapAt_subject hh hP' hlen rfl hc, hex₀⟩
    exact ⟨fun h0 => (htr none τ_p).1 (hl h0), fun h0 => (htr (some α₀) τ_p).2 (hkl h0)⟩
  · have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hw q hq).mpr hv)
    have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
      hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hw q hq).mpr hb) hi)
    obtain ⟨hl, hkl⟩ := hfks q ℓ α₀ α τ_p_0 τ_p w₀
      ⟨hx₀, hnv₀, Env.wrapAt_subject hh hP' hlen rfl hc, hex₀⟩
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have ht := hl h0
      unfold HasType at ht ⊢
      rw [hto]
      exact ht
    · have ht := hkl h0
      unfold HasType at ht ⊢
      rw [hto]
      exact ht

variable {Δ : TyVarCtx} in
/-- **The carry of a current-frame rewrite of a walk anchor keeping its BC view, the pre-wrap FKS of
    the target given** (round m605B: the core of `Env.anchorRewrite_carryCur_m428B`, whose FKS half is
    `Env.FrozenKillStepsPreWrap.chainAtG_m428B` from the mutable-borrow correspondence; FF-NORM's is
    `Env.FrozenKillStepsPreWrap.ffWrite_m605B` from the fields' interface). -/
theorem Env.anchorRewrite_carryCurF_m605B {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω)
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {K K' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q K) (hwK : Write root Q K' out)
    (hto : K'.toBC = K.toBC)
    (hsub : ∀ Λ, K.loanSet ⊆ Λ →
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ K K')
    (hwfK' : K'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (half : K.AllValidLifetimes (Env.hctx Γ Ω) → K'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : K.ACKept K') (hres : K.ResKept K')
    (hfks' : (Ω.update i out).hidden = Ω.hidden → (Ω.update i out).anchors = Ω.anchors →
      Env.FrozenKillStepsPreWrap D Δ Γ (Ω.update i out))
    (hKv' : ∀ e, K'.visibleChildAt e = none)
    (hKmb : ∀ ℓ α₀ α τ_p_0 τ_p w, K' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hctK : K.IsContentContainer) (hctK' : K'.IsContentContainer) :
    Env.PostWalkCarry D Δ Γ Ω (Ω.update i out) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrE : EnvRead Ω ⟨i, Q⟩ K := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ K' (Ω.update i out) := .base hl hwK rfl
  have hsubK := hsub Ω.loanSet hrE.loanSet_subset
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset hsubK
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halOut := halRoot.write hwK (half (halRoot.read hrK))
  obtain ⟨hmbOut, hsbOut⟩ := hs.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (hwK.acKept hrK hQ.bot_not_mem hanc)
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hinv.hiddenWf hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  have hr : Reorg D Δ Γ Ω Γ (Ω.update i out) :=
    Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv)
  have hh : (Ω.update i out).hidden = Ω.hidden := hb.hidden_eq
  have ha : (Ω.update i out).anchors = Ω.anchors := hb.anchors_eq
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := hb.hctx_eq
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK hto
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq hctK'])
  have hof : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) :=
    hinv.outerRevealedCovered.of_outFrames_hctx (fun p hp => by rwa [hof] at hp)
      (fun a => by rw [hh]) hK
  have hf := Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_of_kept hwK hrK hres) horc (fun hge => absurd hcur (Nat.not_lt.mpr hge))
  refine ⟨hr, hf.simInvariantCore hinv, hfks' hh ha,
    Env.toBC_update_of_toBC hl hto', hh, ha,
    fun Γ₀ hvf => hvf.write_samePayloads hrE hwE (fun hm => hQ.var_not_mem hm)
      (Call.subtype_varPayloads hsubK),
    fun hpre => hpre.chainAt hrE hwE hto hKv' hKmb hK hh ha, ?_⟩
  rw [hof]
  exact Call.FrameTransport.refl _

namespace Env.PostWalkStepFF_m605B

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}

/-- **FF-NORM is a legal walk step: the carry** (round m605B; `Env.anchorRewrite_carryCurF_m605B` with
    the step's facts — the Reorg-Subtype of the fold, its well-formedness and validity, the anchors and
    unreserved loans kept by the fields' interface — and the pre-wrap FKS across the fold-field
    rewrite, `Env.FrozenKillStepsPreWrap.ffWrite_m605B`). -/
theorem carry (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (h : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') : Env.PostWalkCarry D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, φ, hget, hcur, hQ, hrK, hwK, -, -,
    hlr, hsub, -, hwfK', half, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ)
      (Ω.update i out) := .base hl hwK rfl
  have hanc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).ACKept
      (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ) := fun {Γa} hd => by
    have ha := hlr.anchors Γa
    simp only [Value.AnchorsDead, Value.AnchorsContained] at ha hd ⊢
    exact ⟨⟨hd.1, ha.1 hd.2⟩, ha.2⟩
  have hres : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).ResKept
      (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ) := fun r hr => by
    have h' := hlr.res r (by simpa [Value.resFalseLoans] using hr)
    simpa [Value.resFalseLoans] using h'
  exact Env.anchorRewrite_carryCurF_m605B hinv hget hcur hQ hrK hwK Value.toBC_adtFolded_m605B
    (fun Λ _ => hsub Λ) hwfK' half hanc hres
    (fun hh ha => hfks.ffWrite_m605B hlr hrE hwE hh ha)
    Value.visibleChildAt_fold_m605B (fun _ _ _ _ _ _ he => by cases he) trivial trivial

end Env.PostWalkStepFF_m605B

variable {Δ : TyVarCtx} in
/-- **F‴ₕ across a fold-field rewrite** (round m605B, FF-NORM; the twin of
    `Env.FrozenKillStepsPreWrap.ffWrite_m605B`): a borrow strictly below the written fold is one of the
    old fields at the same position whose content typings in the kills transfer, not visible, its folds
    hiding a chain kept; a borrow elsewhere is the source's, its content keeping its BC view. -/
theorem Env.FksViewHidUnprot_m112D.ffWrite_m605B {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs vs' : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hlr : Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) (.tuple vs) (.tuple vs'))
    (hr : EnvRead Ω π (.adt T n false hd τs vs ηs ζ φ))
    (hw : EnvWrite Ω π (.adt T n false hd τs vs' ηs ζ φ) Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨-, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hh ha
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hw
    rfl
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha]) hu
  intro q ℓ α₀ a τ_p_0 τ_p w' hx hnv hne hnp
  rw [hK]
  rcases EnvWrite.ffH_mbBack_m605B hlr hr hw hx with ⟨e, R', rfl, w₀, hx₀, htr⟩ |
    ⟨hq, w₀, hx₀, hto⟩
  · obtain ⟨p, P⟩ := π
    have hnv₀ : ¬ Ω.VisiblePath ((⟨p, P⟩ : Path) ++ (e :: R')) :=
      Env.not_visiblePath_below_m428B hr Value.visibleChildAt_fold_m605B e R'
    have hnp₀ : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ((⟨p, P⟩ : Path) ++ (e :: R')) α₀) ∨
        (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ((⟨p, P⟩ : Path) ++ (e :: R')) a) :=
      hnp.imp
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp',
          fun hi => hex (EnvWrite.ffH_hidingChain_fwd_m605B hlr hr hw hch hi)⟩)
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp',
          fun hi => hex (EnvWrite.ffH_hidingChain_fwd_m605B hlr hr hw hch hi)⟩)
    exact (htr (some a) τ_p).2 (hfv _ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ hnv₀ hne hnp₀)
  · have hnv₀ : ¬ Ω.VisiblePath q := fun hv => hnv ((EnvWrite.visiblePath_iff hw q hq).mpr hv)
    have htr_ex : ∀ y, ¬ Ω'.InsideFoldedHidingChain q y → ¬ Ω.InsideFoldedHidingChain q y :=
      fun y hex hi => hex (Env.InsideFoldedHidingChain.transport (fun η hη => (hch y) ▸ hη)
        (fun β hb => (EnvWrite.insideFoldedHiding_iff hw q hq).mpr hb) hi)
    have hnp₀ : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain q α₀) ∨
        (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain q a) :=
      hnp.imp
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex α₀ hex⟩)
        (fun ⟨hh', hnp', hex⟩ => ⟨by rwa [hh] at hh', by rwa [hP'] at hnp', htr_ex a hex⟩)
    have ht := hfv q ℓ α₀ a τ_p_0 τ_p w₀ hx₀ hnv₀ hne hnp₀
    unfold HasType at ht ⊢
    rw [hto]
    exact ht

/-- **F‴ₕ across FF-NORM** (round m605B). -/
theorem Env.PostWalkStepFF_m605B.fvh_m605B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') (hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, φ, hget, -, -, hrK, hwK, -, -,
    hlr, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact hfv.ffWrite_m605B hlr (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl) hh ha

variable {Δ : TyVarCtx} in
/-- **The carry of a current-frame rewrite of a walk anchor keeping its BC view** (the
    anchor-generic core of `Env.fieldRewrite_carryOAt_m140D` + `Env.fieldWalk_carryG_m139A` at a
    current-frame binding: the anchor `K` at the folded spine `Q`, a node without visible
    children — a fold or an activated reserved borrow —, rewritten into `K'` with the same BC
    view by an LLBCα subtyping at its index; its facts: well formed, validity, anchors,
    unreserved loans, the correspondence of its mutable borrows, the crossing fact of the walk
    gate). Used by the restated RAISE-DR kind (round m428B). -/
theorem Env.anchorRewrite_carryCur_m428B {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    {i : Nat} {x : String} {root out : Value} {Q P : PathElems} {K K' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q K) (hwK : Write root Q K' out)
    (hto : K'.toBC = K.toBC)
    (hsub : ∀ Λ, K.loanSet ⊆ Λ →
      Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ K K')
    (hwfK' : K'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (half : K.AllValidLifetimes (Env.hctx Γ Ω) → K'.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : K.ACKept K')
    (hres : K.ResKept K') (hmc : Value.MbCorr K K' P)
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q) K K' P)
    (hKv : ∀ e, K.visibleChildAt e = none) (hKv' : ∀ e, K'.visibleChildAt e = none)
    (hKmb : ∀ ℓ α₀ α τ_p_0 τ_p w, K' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hctK : K.IsContentContainer) (hctK' : K'.IsContentContainer) :
    Env.PostWalkCarry D Δ Γ Ω (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ K := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ K' (Ω.update i out) := .base hl hwK rfl
  exact Env.anchorRewrite_carryCurF_m605B hinv hget hcur hQ hrK hwK hto hsub hwfK' half hanc hres
    (fun hh ha => hfks.chainAtG_m428B hrE hKv hwE hto hmc
      (Env.hctx_congr (fun a => by rw [hh]) fun q => by rw [ha]) hh ha
      (fun P₁' P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ hS =>
        hcr P₁' P₂ ℓ α₀ α τ_p_0 τ_p w w' hP h₁ h₂ (.inr (.inr (.inl hS)))))
    hKv' hKmb hctK hctK'

namespace Env.PostWalkStepRD_m385I

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env}

/-- **RAISE-DR is a legal walk step: the carry** (`Env.PostWalkCarry`; round m428B: by the
    anchor-generic current-frame carry `Env.anchorRewrite_carryCur_m428B` with the chain's facts —
    the LLBCα Reorg-Subtype of the anchor by `Value.RaiseDR_m385I.subtype`, its well-formedness,
    validity, anchors, unreserved loans and mutable-borrow correspondence; the anchor is a fold or
    an activated reserved borrow, `Value.RaiseDR_m385I.ends`). -/
theorem carry (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') : Env.PostWalkCarry D Δ Γ Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨i, x, root, out, Q, K, K', P, C, hcr, hget, hQ, hrK, hwK, hrw, hto, rfl, hcur⟩ := h
  obtain ⟨hKv, hKv', hKmb, hctK, hctK'⟩ := hrw.ends
  exact Env.anchorRewrite_carryCur_m428B hinv hfks hget hcur hQ hrK hwK hto (hrw.subtype hD)
    hrw.wf.2 hrw.allValid hrw.anchors hrw.resKept hrw.mbCorr hcr hKv hKv' hKmb hctK hctK'

/-- **RAISE-DR is an LLBCα reorganization with the BC view unchanged** (the first and fourth
    components of the carry). -/
theorem reorg (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') : Reorg D Δ Γ Ω Γ Ω' ∧ Ω'.toBC = Ω.toBC :=
  let hc := carry hinv hfks h
  ⟨hc.1, hc.2.2.2.1⟩

end Env.PostWalkStepRD_m385I

/-- **A walk step carries the FKS-free part of `sim_inv` and the pre-wrap `frozen_kill_steps`**
    (`Env.PostWalkCarry`), by its kind (`Env.PostWalkStepW.kinds`): a ⊥ leaf at the anchor's field
    (`Env.PostWalkStepB.carry`), a VML leaf there (`Env.PostWalkStepV.carry`), a chain
    (`Env.PostWalkStepC.carry`), a de-reservation there (`Env.PostWalkStepR.carry`) or an ARL
    wrap there (`Env.PostWalkStepA.carry`); a DEAD-RIGHT-F step (round m15) by
    `Env.FoldDeadRightAt.carry_m17w3`; an AWc step (round m332A; AWc since m423B) by
    `Env.PostWalkStepAWc_m419I.carry`; a RAISE-DR step (round m391A) by
    `Env.PostWalkStepRD_m385I.carry`; an FF-NORM step (round m605B) by
    `Env.PostWalkStepFF_m605B.carry`; an RC-W step (round m620A) by its carry conjunct
    (`Env.PostWalkStepRC_m620A.carry`). -/
theorem Env.PostWalkStep.carry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStep D Δ Γ Tr Ω Ω') :
    Env.PostWalkCarry D Δ Γ Ω Ω' := by
  rcases h with h | ⟨i, hfd, hG⟩ | h | h | h | h | h
  rotate_left
  · exact hfd.carry_m17w3 hinv hfks hG
  · exact h.carry hinv hfks
  · exact h.carry hinv hfks
  · exact h.carry hinv hfks
  · /- round m605B: FF-NORM -/
    exact h.carry hinv hfks
  · /- round m620A: RC-W, its own carry conjunct -/
    exact h.carry
  rcases h.kinds with hB | hV | hC | hR | hA
  · exact hB.carry hinv hfks
  · exact hV.carry hinv hfks
  · exact hC.carry hinv hfks
  · exact hR.carry hinv hfks
  · exact hA.carry hinv hfks

/-- **The walk** carries `Env.PostWalkCarry` from its start to its end. -/
theorem Env.postWalk_carry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω_w : Env} (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω_w)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) :
    Env.PostWalkCarry D Δ Γ Ω Ω_w := by
  induction hwalk with
  | refl =>
      exact ⟨.refl, hinv, hfks, rfl, rfl, rfl, fun _ h => h, id, Call.FrameTransport.refl _⟩
  | tail _ hstep ih =>
      obtain ⟨hr₁, hinv₁, hfks₁, ht₁, hh₁, ha₁, hv₁, hp₁, hF₁⟩ := ih
      obtain ⟨hr₂, hinv₂, hfks₂, ht₂, hh₂, ha₂, hv₂, hp₂, hF₂⟩ := hstep.carry hinv₁ hfks₁
      exact ⟨hr₁.trans hr₂, hinv₂, hfks₂, ht₂.trans ht₁, hh₂.trans hh₁, ha₂.trans ha₁,
        fun Γ₀ h => hv₂ Γ₀ (hv₁ Γ₀ h), fun h => hp₂ (hp₁ h), hF₁.trans hF₂⟩

end BorrowCheck.LLBCA

end

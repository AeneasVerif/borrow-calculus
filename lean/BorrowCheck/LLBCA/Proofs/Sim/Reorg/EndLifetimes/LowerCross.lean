module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SpineCross
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLower

/-!
# The LOWER crossing (R27.12 §2, F2)

`Env.LowerStepAtDepthF` replaces, at a loan-spine path of a folded field, the header `αs` of an
unanchored folded value `K₁ = T⟨αs⟩(τs)` by `αs'`. The BC view of `K₁` is `T⟨αs⟩(τs)`, so a
crossed borrow `E₂` sees the leaf `T⟨αs⟩(τs) ↦ T⟨αs'⟩(τs)`. The generic spine crossing
(`SpineCross.lean`) applies with:

* **the leaf condition `BC.LowerOK`**: every changed position is covariant, or dead before and
  after (`Subtype.lowerFoldedHeader` asks only `LftComp` in the step's context);
* **the forbidden lifetimes `BC.LowerBad`**: above a live lifetime below a changed covariant old
  argument (the NORM condition, per position: a target region `x ≤ old` must be dead, so that
  `x ≤ new`);
* **non-structure folded types** (`hns`: Subtype-Adt-Struct / -Adt-Struct-Adt compare the field
  types, which the header instantiates);
* **forgettability of the lowered header** (`hleafB`, read only at Subtype-Bot /
  MutableLoan-RightForget at or above `K₁`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- The changed positions of a LOWER are covariant, or dead before and after, in `Θ₀`. -/
def LowerOK (Θ₀ : LftCtx) (T_d : TypeDecl) (αs αs' : List (Option Lifetime)) : Prop :=
  αs.length = αs'.length ∧ ∀ j a a', αs[j]? = some a → αs'[j]? = some a' →
    a' = a ∨ T_d.lftVariance j = .covariant ∨ (LftDead Θ₀ a ∧ LftDead Θ₀ a')

/-- Above a lifetime of `Θ₀` that is live and below a changed covariant old argument. -/
def LowerBad (Θ₀ : LftCtx) (T_d : TypeDecl) (αs αs' : List (Option Lifetime))
    (μ : Option Lifetime) : Prop :=
  ∃ j a, αs[j]? = some a ∧ αs'[j]? ≠ some a ∧ T_d.lftVariance j = .covariant ∧
    ∃ γ ∈ Θ₀.live, LftLe Θ₀ (some γ) a ∧ LftLe Θ₀ (some γ) μ

theorem LowerBad.up (Θ₀ : LftCtx) (T_d : TypeDecl) (αs αs' : List (Option Lifetime)) :
    BadUp Θ₀ (LowerBad Θ₀ T_d αs αs') := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, a, -, -, -, γ, hγ, -, hle⟩
    cases LftLe.dead_of_le_none hle rfl with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq hn => cases hα_eq; exact hn hγ
  · rintro ν δ - ⟨j, a, ha, ha', hv, γ, hγ, hγa, hγν⟩ hνδ
    exact ⟨j, a, ha, ha', hv, γ, hγ, hγa, .trans hγν hνδ⟩

/-- **The leaf at one position.** If the LOWER condition holds at `j` and no live lifetime of `Θ`
    below the changed covariant `a` is the target region `x`, then `LftComp a x` gives
    `LftComp a' x`. -/
theorem LftComp.lower {Θ₀ Θ : LftCtx} (hΘ : CtxBelow Θ₀ Θ) {v : Variance}
    {a a' x : Option Lifetime}
    (hcond : a' = a ∨ v = .covariant ∨ (LftDead Θ₀ a ∧ LftDead Θ₀ a'))
    (hsafe : v = .covariant → a' ≠ a → ∀ x', x = some x' → x' ∈ Θ.live → LftLe Θ (some x') a →
      False)
    (h : LftComp Θ v a x) : LftComp Θ v a' x := by
  by_cases he : a' = a
  · subst he
    exact h
  rcases hcond with he' | hv | ⟨hd, hd'⟩
  · exact absurd he' he
  · subst hv
    have hle : LftLe Θ x a := h
    have hx : LftDead Θ x := by
      cases x with
      | none => exact (.emptyDead rfl)
      | some x' =>
          by_cases hl : x' ∈ Θ.live
          · exact (hsafe rfl he x' rfl hl hle).elim
          · exact .dead rfl hl
    exact (LftLe.deadLe hx : LftLe Θ x a')
  · have hdΘ := hΘ.le.lftDead hd
    have hdΘ' := hΘ.le.lftDead hd'
    cases v with
    | covariant =>
        have hle : LftLe Θ x a := h
        exact (LftLe.deadLe (hdΘ.leDead hle) : LftLe Θ x a')
    | contravariant => exact (LftLe.deadLe hdΘ' : LftLe Θ a' x)
    | invariant =>
        obtain ⟨-, hxa⟩ := h
        exact ⟨LftLe.deadLe hdΘ', LftLe.deadLe (hdΘ.leDead hxa)⟩

theorem LftVar.ofOpt_injective : Function.Injective LftVar.ofOpt := by
  intro a b h
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some y => simp [LftVar.ofOpt] at h
  | some x =>
      cases b with
      | none => simp [LftVar.ofOpt] at h
      | some y =>
          simp only [LftVar.ofOpt, Option.map_some, Option.some.injEq, LftVar.free.injEq] at h
          rw [h]

/-- A free argument of an ADT type is one of its lifetimes. -/
theorem mem_lifetimes_adt_arg {T : String} {αs : List (Option Lifetime)} {τs : List Ty}
    {j : Nat} {x : Lifetime} (h : αs[j]? = some (some x)) :
    x ∈ (Ty.adt T (αs.map LftVar.ofOpt) τs).lifetimes := by
  simp only [Ty.lifetimes]
  refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ?_))
  exact ⟨LftVar.ofOpt (some x), List.mem_map_of_mem (List.mem_of_getElem? h),
    by simp [LftVar.ofOpt, LftVar.toFree?]⟩

section Lower

variable {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ : LftCtx} {T : String} {T_d : TypeDecl}
  {αs αs' : List (Option Lifetime)} {τs : List Ty}

/-- The safety condition at one position, from a safe target naming the region. -/
theorem LowerBad.safe {Θ : LftCtx} (hΘ : CtxBelow Θ₀ Θ) {j : Nat} {a a' x : Option Lifetime}
    (ha : αs[j]? = some a) (ha' : αs'[j]? = some a')
    (hx : ∀ x', x = some x' → ¬ LowerBad Θ₀ T_d αs αs' (some x')) :
    T_d.lftVariance j = .covariant → a' ≠ a → ∀ x', x = some x' → x' ∈ Θ.live →
      LftLe Θ (some x') a → False := by
  intro hv hne x' hx' hl hle
  refine hx x' hx' ⟨j, a, ha, by rw [ha']; exact fun h => hne (Option.some.inj h), hv, x',
    hΘ.live x' hl, (hΘ.lftLe _ _ hle).resolve_left ?_, .reflOld rfl⟩
  intro hd
  cases hd with
  | emptyDead hα_eq => cases hα_eq
  | dead hα_eq hn => cases hα_eq; exact hn hl

/-- The lowered value is a subtype of the old one under the safety condition (the `Refl` case). -/
theorem SubtypeTF.lower_refl (hT : D.HasTypeDecl T T_d) (hok : LowerOK Θ₀ T_d αs αs')
    (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ) {Θ : LftCtx} (hΘ : CtxBelow Θ₀ Θ)
    (hu : SpineTgtOK (LowerBad Θ₀ T_d αs αs') (.adt T (αs.map LftVar.ofOpt) τs)) (Α : LftSet) :
    SubtypeTF D Δ Θ Α (.adt T (αs'.map LftVar.ofOpt) τs) (.adt T (αs.map LftVar.ofOpt) τs) := by
  refine .adt rfl rfl hT hok.1.symm (fun i hi => ?_) rfl (fun j hj => ?_) (fun j hj _ => ?_)
    (fun j hj => hτs _ (List.getElem_mem _)) (fun j hj => hτs _ (List.getElem_mem _))
  · have hi' : i < αs.length := hok.1 ▸ hi
    have ha : αs[i]? = some αs[i] := List.getElem?_eq_getElem hi'
    have ha' : αs'[i]? = some αs'[i] := List.getElem?_eq_getElem hi
    exact LftComp.lower hΘ (hok.2 i _ _ ha ha')
      (LowerBad.safe hΘ ha ha' fun x' hx' => hu x' (mem_lifetimes_adt_arg (by rw [ha, hx'])))
      LftComp.refl_self
  · cases T_d.tyVarVariance j with
    | covariant => exact .covariant (.refl rfl)
    | contravariant => exact .contravariant (.refl rfl)
    | invariant => exact .invariant (.refl rfl) (.refl rfl)
  · exact SubtypeMV.refl_self

/-- The lowered value is compatible with the old one. -/
theorem Compat.lower (hlen : αs.length = αs'.length) :
    Compat D (.adt T (αs.map LftVar.ofOpt) τs) (.adt T (αs'.map LftVar.ofOpt) τs) :=
  .adt rfl rfl hlen rfl fun _ _ => .reflOld rfl

/-- **The LOWER leaf**: the derivations of a folded value against a safe target keep it with the
    lowered header (Subtype-Adt position by position; the target-side rules and Subtype-Bot by
    the generic helpers). -/
theorem SubtypeTF.lower_leaf (hT : D.HasTypeDecl T T_d) (hok : LowerOK Θ₀ T_d αs αs')
    (hns : ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []))
    (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hB : SpineRecB D Δ Θ₀ (LowerBad Θ₀ T_d αs αs') (.adt T (αs.map LftVar.ofOpt) τs)
      (.adt T (αs'.map LftVar.ofOpt) τs))
    (Θ : LftCtx) (Α : LftSet) (τ : Ty)
    (hrec : SpineRecA D Δ Θ₀ (LowerBad Θ₀ T_d αs αs') (.adt T (αs.map LftVar.ofOpt) τs)
      (.adt T (αs'.map LftVar.ofOpt) τs) (sizeOf τ))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK (LowerBad Θ₀ T_d αs αs') Α)
    (hτ : SpineTgtOK (LowerBad Θ₀ T_d αs αs') τ)
    (h : SubtypeTF D Δ Θ Α (.adt T (αs.map LftVar.ofOpt) τs) τ) :
    SubtypeTF D Δ Θ Α (.adt T (αs'.map LftVar.ofOpt) τs) τ := by
  have hcomp : Compat D (.adt T (αs.map LftVar.ofOpt) τs) (.adt T (αs'.map LftVar.ofOpt) τs) :=
    Compat.lower hok.1
  cases h with
  | refl he =>
      subst he
      exact SubtypeTF.lower_refl hT hok hτs hΘ hτ Α
  | adt h0 h1 hT' hlenα hcmp hlenτ hargs hcall hwf' hwf =>
      simp only [Ty.adt.injEq] at h0
      obtain ⟨rfl, hαs, rfl⟩ := h0
      obtain rfl := (List.map_injective_iff.mpr LftVar.ofOpt_injective) hαs
      subst h1
      obtain rfl := hT.unique hT'
      rename_i αs''
      refine .adt rfl rfl hT (hok.1.symm.trans hlenα) (fun i hi => ?_) hlenτ hargs hcall hwf' hwf
      have hi' : i < αs.length := hok.1 ▸ hi
      have ha : αs[i]? = some αs[i] := List.getElem?_eq_getElem hi'
      have ha' : αs'[i]? = some αs'[i] := List.getElem?_eq_getElem hi
      exact LftComp.lower hΘ (hok.2 i _ _ ha ha')
        (LowerBad.safe hΘ ha ha' fun x' hx' => hτ x' (by
          refine mem_lifetimes_adt_arg (j := i) ?_
          rw [List.getElem?_eq_getElem (hlenα ▸ hi'), hx']))
        (hcmp i hi')
  | adtStruct _ h0 h1 hT' _ hc1 hc2 =>
      simp only [Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      obtain rfl := hT.unique hT'
      exact absurd ⟨hc1, hc2⟩ hns
  | adtStructAdt _ h0 h1 hT' hc1 hc2 =>
      simp only [Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      obtain rfl := hT.unique hT'
      exact absurd ⟨hc1, hc2⟩ hns
  | adtVariants h0 _ _ hT' hc1 hc2 =>
      /- round m639A: Subtype-Adt-Variants needs a structure, as Subtype-Adt-Struct -/
      simp only [Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      obtain rfl := hT.unique hT'
      exact absurd ⟨hc1, hc2⟩ hns
  | mutLoanRight h0 h1 hsub =>
      subst h0 h1
      exact SubtypeTF.spine_mutLoanRight hrec hΘ hΑ hτ hsub
  | mutLoanRightForget h0 h1 hsub hf =>
      subst h0 h1
      exact SubtypeTF.spine_mutLoanRightForget hrec hB hΘ hΑ hτ hsub hf
  | shrLoanRight h0 h1 hsub =>
      subst h0 h1
      exact SubtypeTF.spine_shrLoanRight (LowerBad.up Θ₀ T_d αs αs') hrec hΘ hΑ hτ hsub
  | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      exact SubtypeTF.spine_resLoanRight hrec hΘ hΑ hτ hd hc₁ hc₂ hsub hw₁ hw₂
  | resBorrowRight h1 hsub hw =>
      subst h1
      exact SubtypeTF.spine_resBorrowRight hrec hΘ hΑ hτ hsub hw
  | bot h0 h1 hf hc hw =>
      subst h0 h1
      exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
  | mutBorrowDeadRight h1 hd hf hpc hc =>
      exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
  | shrBorrowDeadRight h1 hd hf hc =>
      exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
  | _ => simp only [reduceCtorEq] at *

/-- **The LOWER crossing.** -/
theorem SubtypeTF.lowerPath (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hok : LowerOK Θ₀ T_d αs αs') (hns : ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []))
    (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hB : SpineRecB D Δ Θ₀ (LowerBad Θ₀ T_d αs αs') (.adt T (αs.map LftVar.ofOpt) τs)
      (.adt T (αs'.map LftVar.ofOpt) τs))
    {E : Ty → Ty → Ty → Prop}
    (hE : ∀ τ_p σ₀ σ₀', E τ_p σ₀ σ₀' → SpineResRechoice D Δ Θ₀ (LowerBad Θ₀ T_d αs αs') τ_p σ₀)
    {σ σ' : Ty}
    (hp : SpineSafePath (LowerBad Θ₀ T_d αs αs') E (.adt T (αs.map LftVar.ofOpt) τs)
      (.adt T (αs'.map LftVar.ofOpt) τs) σ σ') (hwf : σ.WellFormed D Δ)
    {Θ : LftCtx} {Α : LftSet} {τ : Ty} (hΘ : CtxBelow Θ₀ Θ)
    (hΑ : SpineIdxOK (LowerBad Θ₀ T_d αs αs') Α) (hτ : SpineTgtOK (LowerBad Θ₀ T_d αs αs') τ)
    (h : SubtypeTF D Δ Θ Α σ τ) : SubtypeTF D Δ Θ Α σ' τ :=
  SubtypeTF.spinePath hD (LowerBad.up Θ₀ T_d αs αs') (Compat.lower hok.1)
    (fun _ hΘ' hu Α' => SubtypeTF.lower_refl hT hok hτs hΘ' hu Α') hB
    (SubtypeTF.lower_leaf hT hok hns hτs hB) hE hp hwf hΘ hΑ hτ h

end Lower

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The BC view of an unanchored folded value. -/
theorem Value.toBC_folded {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} :
    (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC =
      BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs := by
  simp only [Value.toBC, BC.Ty.adt.injEq, true_and, and_true]
  induction αs with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons] at ih ⊢
      rw [← ih]
      simp

/-- **The BC view of a write along a loan spine is a spine path** (`BC.Ty.SpinePath`) of the
    BC views of the old and new nodes: hidden shared loans are transparent, activated reserved
    nodes keep the view. -/
theorem Write.toBC_spinePath {S : BC.Ty → Prop} {R : Option Lifetime → Prop} {E : BC.Ty → BC.Ty → BC.Ty → Prop}
    {act : Bool}
    {old new : Value} :
    ∀ (P : PathElems) {source target : Value},
      source.LoanSpineAlong act P → source.NormSpineOK S R P →
      Read source P old → Write source P new target →
      BC.Ty.SpinePath (fun _ _ p => S p) R E old.toBC new.toBC source.toBC target.toBC
  | [], source, target, _, _, hr, hw => by
      obtain rfl := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho =>
          subst ho
          exact .here
      | _ => simp_all
  | e :: P, source, target, hP, hok, hr, hw => by
      have hroot := hok.root
      cases source with
      | box w =>
          cases e with
          | deref =>
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .box (Write.toBC_spinePath P hP (hok.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ' α₀' α' τ0' τ' w =>
          cases e with
          | deref =>
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .mutBorrow hroot (Write.toBC_spinePath P hP (hok.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | fakeMutLoan α w =>
          cases e with
          | loan =>
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC]
                  exact .mutLoan (Write.toBC_spinePath P hP (hok.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | shrLoan vis ℓ' β w =>
          cases e with
          | loan =>
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  cases vis with
                  | true =>
                      simp only [Value.toBC]
                      exact .shrLoan hroot (Write.toBC_spinePath P hP (hok.child rfl) hrc hin)
                  | false =>
                      simp only [Value.toBC]
                      exact Write.toBC_spinePath P hP (hok.child rfl) hrc hin
              | _ => simp_all
          | _ => exact hP.elim
      | resLoan res ℓ' α₀' α' τ_p' w vis β₀ β τ_f τs =>
          cases res with
          | true => exact hroot.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | ifThenElse s b w τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  cases b with
                  | true =>
                      simp only [Value.toBC, if_true]
                      exact .iteLeft (Write.toBC_spinePath P hP (hok.child rfl) hrc hin)
                  | false =>
                      simp only [Value.toBC, Bool.false_eq_true, if_false]
                      exact .iteRight (Write.toBC_spinePath P hP (hok.child rfl) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.toBC, List.map_set]
                  exact .tuple (by simp [hv])
                    (Write.toBC_spinePath P hPv (hok.child (by simp [Value.childAt, hv])) hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hv, hPv⟩ := hP
                  cases hw with
                  | fieldAdt hvs hget hp ho hin =>
                      cases hvs; cases hp; subst ho
                      rw [hv] at hget; cases hget
                      obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                      simp only [Value.toBC, List.map_set]
                      exact .cons (by simp [hv])
                        (Write.toBC_spinePath P hPv (hok.child (by simp [Value.childAt, hv])) hrc
                          hin)
                  | _ => simp_all
              | _ => exact hP.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨w, hv, hPv⟩ := hP
              cases hw with
              | fieldVariants hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  have ih := Write.toBC_spinePath (E := E) P hPv
                    (hok.child (by simp [Value.childAt, hv])) hrc hin
                  simp only [Value.toBC, List.map_set]
                  /- round m639A: the present variant `n` is in the BC view when `n < V.length`;
                     otherwise the view drops it and the write is invisible -/
                  by_cases hn : n < V.length
                  · have h := BC.Ty.SpinePath.variants (T := T) (τs := τs) (k := i)
                      (BC.Variants.lookup_set_self (x := some (vs.map Value.toBC)) hn)
                      (by simp [hv]) ih
                    rwa [List.set_set] at h
                  · rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]
                    exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan =>
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  simp only [Value.toBC]
                  exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan =>
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  simp only [Value.toBC]
                  exact .keep
              | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim


/-- **The crossing fact of a LOWER along a loan spine** (R27.12 F2): a crossed borrow's stored
    form `Θ ⊢ w : τ` survives the LOWER of the folded value `K₁ = T⟨αs₁⟩(τs₁)` to `T⟨αs'₁⟩(τs₁)`
    at the loan-spine path `S` of `w`, under `BC.LowerOK`, for a non-structure type, when the
    crossed promise and the spine's crossed promises and visible shared-loan regions name no
    `BC.LowerBad` lifetime, given the forgettability of the lowered header (`hB`). -/
theorem Value.LoanSpineCrossFact.of_lowerSafe {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) {Θ₀ Θ : LftCtx} (hΘ : BC.CtxBelow Θ₀ Θ) {w : Value} {S : PathElems}
    {τ : BC.Ty} {act : Bool} {T₁ : String} {n₁ : Nat} {αs₁ αs'₁ : List (Option Lifetime)}
    {θ₁ : BC.Ty} {τs₁ : List BC.Ty} {vs₁ : List Value} {ηs₁ : List Lifetime} {φ₁ : Bool}
    {T_d₁ : BC.TypeDecl} (hT : D.HasTypeDecl T₁ T_d₁) (hok : BC.LowerOK Θ₀ T_d₁ αs₁ αs'₁)
    (hns : ¬ (T_d₁.constructors.length = 1 ∧ T_d₁.ctorExists 0 = []))
    (hτs : ∀ τ' ∈ τs₁, τ'.WellFormed D Δ.toBC)
    (hB : BC.SpineRecB D Δ.toBC Θ₀ (BC.LowerBad Θ₀ T_d₁ αs₁ αs'₁)
      (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁) (.adt T₁ (αs'₁.map BC.LftVar.ofOpt) τs₁))
    (hwfσ : w.toBC.WellFormed D Δ.toBC) (hS : w.LoanSpineAlong act S)
    (hsafe : w.NormSpineOK (BC.SpineTgtOK (BC.LowerBad Θ₀ T_d₁ αs₁ αs'₁))
      (fun β => ¬ BC.LowerBad Θ₀ T_d₁ αs₁ αs'₁ β) S)
    (hr : Read w S (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
    (hτ : BC.SpineTgtOK (BC.LowerBad Θ₀ T_d₁ αs₁ αs'₁) τ) :
    Value.LoanSpineCrossFact D Δ Θ w S (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁)
      τ := by
  intro w' hw h
  have hp := Write.toBC_spinePath (E := fun _ _ _ => False) S hS hsafe hr hw
  rw [Value.toBC_folded, Value.toBC_folded] at hp
  exact (BC.SubtypeTF.lowerPath hD hT hok hns hτs hB (fun _ _ _ h => h.elim) hp
    hwfσ hΘ BC.SpineIdxOK.empty hτ
    (h.toTransFree hD hwfσ)).toSubtype

/-- **The LOWER-at-depth crossing** (R27.12 §2, item 1 of the LOWER round), in the plug-in form of
    `Env.NormStepAtDepthF.crossTracked`: the step's field `f`, spine `P` and lowered folded value,
    and, under the LOWER conditions, every selected crossed borrow keeps its form in each clause
    context below `Θ₀`. -/
theorem Env.LowerStepAtDepthF.crossTracked {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.LowerStepAtDepthF D Δ Γ i Ω Ω') :
    ∃ (f f' : Value) (P : PathElems) (T₁ : String) (n₁ : Nat)
      (αs₁ αs'₁ : List (Option Lifetime)) (θ₁ : BC.Ty) (τs₁ : List BC.Ty)
      (vs₁ : List Value) (ηs₁ : List Lifetime) (φ₁ : Bool) (T_d₁ : BC.TypeDecl),
      Env.FieldSpineAt Ω Ω' i f f' ∧ f.LoanSpineAlong false P ∧ Read f P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) ∧
      Write f P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) f' ∧
      D.HasTypeDecl T₁ T_d₁ ∧ αs₁.length = αs'₁.length ∧
      ∀ (Θ₀ : LftCtx), D.WellFormed → BC.LowerOK Θ₀ T_d₁ αs₁ αs'₁ →
        ¬ (T_d₁.constructors.length = 1 ∧ T_d₁.ctorExists 0 = []) →
        (∀ τ' ∈ τs₁, τ'.WellFormed D Δ.toBC) →
        BC.SpineRecB D Δ.toBC Θ₀ (BC.LowerBad Θ₀ T_d₁ αs₁ αs'₁)
          (.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁) (.adt T₁ (αs'₁.map BC.LftVar.ofOpt) τs₁) →
        f.NormSpineOK (BC.SpineTgtOK (BC.LowerBad Θ₀ T_d₁ αs₁ αs'₁))
          (fun β => ¬ BC.LowerBad Θ₀ T_d₁ αs₁ αs'₁ β) P →
        (∀ P₁ ℓ' α₀' α' τ0' τ' w', Read f P₁ (.mutBorrow ℓ' α₀' α' τ0' τ' w') →
          w'.toBC.WellFormed D Δ.toBC) →
        ∀ (Sel : PathElems → Lifetime → Option Lifetime → Prop)
          (Θs : Lifetime → Option Lifetime → LftCtx → Prop),
          (∀ α₀' α' Θ, Θs α₀' α' Θ → BC.CtxBelow Θ₀ Θ) →
          (∀ P₁ P₂ ℓ' α₀' α' τ0' τ' w', P = P₁ ++ .deref :: P₂ →
            Read f P₁ (.mutBorrow ℓ' α₀' α' τ0' τ' w') →
            BC.SpineTgtOK (BC.LowerBad Θ₀ T_d₁ αs₁ αs'₁) τ') →
          f.LoanSpineCrossTracked D Δ Sel Θs P
            (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
    vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, hP, hrc, hwP, hT₁, -, -, -, -, -, hΩ⟩ := h
  refine ⟨vs[k], f', P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁, vs₁, ηs₁, φ₁, T_d₁,
    ⟨x, root, out, Q, T, n, _, τs, vs, ηs, ζ, φ, k, hk, hget, hrK, rfl, hwK, hΩ⟩, hP, hrc, hwP, hT₁,
    hlen₁, fun Θ₀ hD hok hns hτs hB hsafe hwf Sel Θs hΘs hprom => ?_⟩
  intro P₁ P₂ ℓ' α₀' α' τ0' τ' w hPe hr₁ _ Θ hΘ
  have hτ' := hprom P₁ P₂ ℓ' α₀' α' τ0' τ' w hPe hr₁
  subst hPe
  have hrw : Read vs[k] (P₁ ++ [.deref]) w :=
    hr₁.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
  have hP' : vs[k].LoanSpineAlong false ((P₁ ++ [.deref]) ++ P₂) := by simpa using hP
  have hsafe' : vs[k].NormSpineOK (BC.SpineTgtOK (BC.LowerBad Θ₀ T_d₁ αs₁ αs'₁))
      (fun β => ¬ BC.LowerBad Θ₀ T_d₁ αs₁ αs'₁ β) ((P₁ ++ [.deref]) ++ P₂) := by
    simpa using hsafe
  have hr' : Read vs[k] ((P₁ ++ [.deref]) ++ P₂)
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) := by simpa using hrc
  obtain ⟨y, hy, hyr⟩ := Read.split hr'
  cases Read.det hy hrw
  exact Value.LoanSpineCrossFact.of_lowerSafe hD (hΘs _ _ _ hΘ) hT₁ hok hns hτs hB
    (hwf P₁ _ _ _ _ _ _ hr₁) (Value.LoanSpineAlong.read_suffix _ hP' hrw) (hsafe'.of_read hrw)
    hyr hτ'

end BorrowCheck.LLBCA

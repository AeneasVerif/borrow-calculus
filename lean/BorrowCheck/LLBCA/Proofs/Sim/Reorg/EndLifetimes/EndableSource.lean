module

public import BorrowCheck.LLBCA.Proofs.Typing.ForgetMuEntailed
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Typing.EndableGate

public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.EndableExists
public import BorrowCheck.BC.Proofs.ExistsFields
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.HardStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.ReservedReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturnShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.DissolveStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ReservedActivation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PairedNormalization
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivateShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedCyclicActivateShared
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenInvMove


@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

/-! # Endable sources of the lifetime-ending schedule

The scheduling machinery of `Schedule.lean` carries, down a read, evidence that the value read
can give back. This file holds its BC part: `BCValueEndableSource` (a BC type has an endable or
forgettable supertype) and its decomposition into the children of the type
(`BCValueEndableSource_childSources`) and into the give-back facts of a dead borrow
(`BCValueEndableSource.deadBorrow`). -/

/-- Below a dead lifetime, every member of the filter is dead. -/
private theorem filterLe_dead_of_dead {Γ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    (hd : BC.LftDead Γ μ) : ∀ β ∈ BC.LftSet.filterLe Γ μ Α, BC.LftDead Γ β :=
  fun _ hβ => hd.leDead (BC.LftSet.le_of_mem_filterLe hβ)

/-- A lifetime frozen or hidden in `Γ` is live. -/
private theorem LftCtx.hiddenAsFrozen_live {Γ : LftCtx} {α : Lifetime}
    (h : α ∈ Γ.hiddenAsFrozen.frozen) : BC.LftLive Γ α :=
  (Finset.mem_union.mp h).elim (fun h => Γ.frozenLive h) (fun h => Γ.hiddenLive h)

/-- A lifetime hidden in the killed context is live in both contexts. -/
private theorem LftCtx.killSet_hidden_live {Γ : LftCtx} {Alpha : Finset Lifetime} {a : Lifetime}
    (h : a ∈ (Γ.killSet Alpha).hidden) :
    BC.LftLiveOpt (Γ : BC.LftCtx) (some a) ∧ ¬ BC.LftDead (Γ.killSet Alpha) (some a) := by
  have hlive : a ∈ (Γ.killSet Alpha).live := (Γ.killSet Alpha).hiddenLive h
  refine ⟨?_, fun hd => hd.not_live hlive⟩
  simp only [LftCtx.killSet, BC.LftCtx.killSet, Finset.mem_filter] at hlive
  exact hlive.1

/-- Proof-only: the BC type `τ` has, by regular-mode extended subtyping in `ext(Γ.killSet Alpha)`
    (binding nothing), an endable and live supertype or an extended-forgettable one. The
    extended form of the reference `endable_source` restricted to chains binding nothing, with
    the chain composed into one step (ExtSubtype-Trans in `ext(Γ)`, whose seal is itself);
    Lean-only restatement of Session 61 (was plain BC subtyping and plain forgettability), so
    that positional typings, which are extended (option (A′)), carry sources. -/
private def BCValueEndableSource
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (τ : BC.Value) : Prop :=
  ∃ (Α : BC.LftSet) (τ' : BC.Value),
    BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) Α .regular τ τ' ∧
    ((τ'.Endable D Δ.toBC (Γ.killSet Alpha) ∧ τ'.AllValidLifetimes Γ) ∨
      ∃ inside : Bool, BC.ExtForgettable D Δ.toBC (.ext (Γ.killSet Alpha)) none Α inside τ')


private theorem BC.Values.AllValidLifetimes.of_forall {Γ : BC.LftCtx}
    {τs : List BC.Value} (h : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) :
    BC.Values.AllValidLifetimes Γ τs :=
  BC.Values.allValid_iff.mpr h

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value}
    (h : Values.Endable D Δ (Γ.killSet Alpha) vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ (Γ.killSet Alpha) := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Forgettable.tuple_get {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {values : List Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.tuple values))
    (i : Nat) (hi : i < values.length) :
    ∃ Y' : Multiset Lifetime, Forgettable D Δ Γ μ Α Y' inside values[i] := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | var htarget hconstraint => cases htarget
  | tuple htarget hlenY _ _ hlenU _ hUs hcomponents =>
      injection htarget
      subst_vars
      exact ⟨_, ForgettableU.mono_budget (hcomponents i hi (hlenY ▸ hi) (hlenU ▸ hi)) le_rfl
        (hUs i (hlenU ▸ hi) (hlenY ▸ hi))⟩
  | lit htarget => cases htarget
  | mutBorrow htarget hsub hinner => cases htarget
  | deadMutBorrow htarget hinner => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget hsub => cases htarget
  | virtualMutLoan htarget houter hinner => cases htarget
  | fakeMutLoan htarget hallow hinner => cases htarget
  | shrLoan htarget hallow hinner => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget hinner => cases htarget
  | bot htarget => cases htarget
  | adt =>
      simp only [reduceCtorEq] at *

/-- The extended context of an ADT field, without consumed lifetimes, binds nothing when the
    ADT's context binds nothing. -/
private theorem ExtLftCtx.extendC_withConsumed_exists {Γ : BC.ExtLftCtx} (hX : Γ.exists = ∅)
    (C : List BC.LftOptConstraint) : ((Γ.extendC C).withConsumed ∅).exists = ∅ := by
  simp only [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hX,
    Finset.empty_inter]

/-- A field of a forgettable ADT value is forgettable in the field context of
    Forgettable-Adt, `Γ ∪ {μ^? ≤ η⃗}`, with no consumed lifetime. -/
private theorem Forgettable.adt_get {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {values : List Value} {ηs : List Lifetime}
    (h : Forgettable D Δ Γ μ Α Y inside
      (.adt T n? cons αs τs values ηs))
    (i : Nat) (hi : i < values.length) :
    ∃ (C : List BC.LftOptConstraint) (Y' : Multiset Lifetime),
      Forgettable D Δ ((Γ.extendC C).withConsumed ∅) μ Α Y' inside values[i] := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | adt htarget _ _ _ _ _ _ _ _ _ hΓ' hlenY hlenU _ _ hUs hfields =>
      injection htarget
      subst_vars
      exact ⟨_, _, (ForgettableU.mono_budget (hfields i hi (hlenY ▸ hi) (hlenU ▸ hi)) le_rfl
        (hUs i (hlenU ▸ hi) (hlenY ▸ hi))).equiv
        ⟨BC.Ctx.Le.refl _, BC.Ctx.Le.refl _, rfl, Finset.empty_subset _⟩⟩
  | var htarget hconstraint => cases htarget
  | tuple htarget hcomponents => cases htarget
  | lit htarget => cases htarget
  | mutBorrow htarget hsub hinner => cases htarget
  | deadMutBorrow htarget hinner => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget hsub => cases htarget
  | virtualMutLoan htarget houter hinner => cases htarget
  | fakeMutLoan htarget hallow hinner => cases htarget
  | shrLoan htarget hallow hinner => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget hinner => cases htarget
  | bot htarget => cases htarget

/-- A field of a forgettable ADT value is forgettable *in the same context* when the context
    binds and consumes nothing and entails (or kills) the assumptions `μ^? ≤ η⃗, γ⃗` of
    Forgettable-Adt: `Γ ∪ {μ^? ≤ η⃗, γ⃗}` is then equivalent to `Γ`. The field's budget lies in
    the ADT's budget or in the field's hidden lifetimes. -/
private theorem Forgettable.adt_get_clean {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {values : List Value} {ηs : List Lifetime}
    (h : Forgettable D Δ Γ μ Α Y inside (.adt T n? cons αs τs values ηs))
    (hX : Γ.exists = ∅) (hC : Γ.consumed = ∅)
    (hμ : BC.LftDead Γ.ctx μ ∨ ∀ x, x ∈ Y ∨ x ∈ (Value.adt T n? cons αs τs values ηs).hiddenOf →
      BC.LftLe Γ.ctx μ (some x))
    (i : Nat) (hi : i < values.length) :
    ∃ Y' : Multiset Lifetime, (∀ x ∈ Y', x ∈ Y ∨ x ∈ values[i].hiddenOf) ∧
      Forgettable D Δ Γ μ Α Y' inside values[i] := by
  cases h with
  | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | @adt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ γs _ Ys Us htarget _ _ _ _ _ _ hnil _ _ hΓ' hlenY hlenU
      hconsY hnconsY hUs hfields =>
      simp only [Value.adt.injEq] at htarget
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := htarget
      subst hΓ'
      have hiY : i < Ys.length := hlenY ▸ hi
      have hiU : i < Us.length := hlenU ▸ hi
      have hηγ : ∀ y ∈ ηs ++ γs, BC.LftLe Γ.ctx μ (some y) := by
        intro y hy
        rcases hμ with hdead | hent
        · exact .deadLe hdead
        refine hent y ?_
        rcases List.mem_append.mp hy with hy | hy
        · right
          simp only [Value.hiddenOf, Value.hiddenAdt, Multiset.mem_add, Finset.mem_val,
            Finset.mem_union, List.mem_toFinset]
          exact Or.inl (Or.inr hy)
        · left
          cases hcons : cons
          case false =>
            rw [hnil hcons] at hy
            exact absurd hy List.not_mem_nil
          case true =>
            exact Multiset.mem_of_le ((Multiset.le_add_right _ _).trans (hconsY hcons).2.1)
              (by simpa using hy)
      have hEq := BC.ExtLftCtx.extendC_leEach_equiv (Γ := Γ) hηγ
      rw [← BC.ExtLftCtx.extendC_leEach_union, ← BC.ExtLftCtx.extendC_leEach_union] at hEq
      have hnone : (Γ.extendC (BC.LftOptConstraint.leEach none ηs ∪
          BC.LftOptConstraint.leEach none γs)).ctx = Γ.ctx := by
        rw [BC.ExtLftCtx.extendC_leEach_union]
        simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.LftCtx.extend_nil_leEach_none]
      refine ⟨Ys[i], fun x hxY => ?_, ?_⟩
      · cases hcons : cons
        case false =>
          rw [hnconsY hcons i hi hiY] at hxY
          exact .inr hxY
        case true =>
          exact .inl (Multiset.mem_of_le (le_trans (lftBudgetSum_ge hiY) (hconsY hcons).1) hxY)
      · refine (ForgettableU.mono_budget (hfields i hi hiY hiU) le_rfl (hUs i hiU hiY)).equiv
          ⟨?_, ?_, ?_, ?_⟩
        · simpa only [BC.ExtLftCtx.withConsumed, hnone] using hEq.1
        · simpa only [BC.ExtLftCtx.withConsumed, hnone] using hEq.2.1
        · simp only [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hX,
            Finset.empty_inter]
        · rw [hC]
          exact Finset.empty_subset _
  | var htarget hconstraint => cases htarget
  | tuple htarget hcomponents => cases htarget
  | lit htarget => cases htarget
  | mutBorrow htarget hsub hinner => cases htarget
  | deadMutBorrow htarget hinner => cases htarget
  | mutLoan htarget hinner => cases htarget
  | cyclicMutLoan htarget hinner => cases htarget
  | cyclicMutBorrow htarget hsub => cases htarget
  | virtualMutLoan htarget houter hinner => cases htarget
  | fakeMutLoan htarget hallow hinner => cases htarget
  | shrLoan htarget hallow hinner => cases htarget
  | shrBorrow htarget => cases htarget
  | deadShrBorrow htarget => cases htarget
  | box htarget hinner => cases htarget
  | bot htarget => cases htarget

/-- The lifetime arguments of an LLBCα ADT, read in BC, are closed. -/
private theorem coeList_LC (αs : List (Option Lifetime)) :
    ∀ α ∈ (αs : List (Option BC.LftVar)), BC.LftVar.ClosedIn [] α := by
  intro α hα
  simp only [List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
    List.mem_singleton] at hα
  obtain ⟨a, -, rfl⟩ := hα
  exact BC.LftVar.LC_ofOpt [] a

/-- An ADT whose type arguments are compatible with closed ones is closed. -/
private theorem adt_closed_of_compat (hD : D.WellFormed) {T : String}
    {αs : List (Option Lifetime)} {τs τs' : List BC.Value}
    (hlen : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlen ▸ hj)))
    (hτs : BC.Values.ClosedIn [] τs) :
    (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs').Closed := by
  refine ⟨?_, BC.Values.LC_iff.mpr ?_⟩
  · intro α hα
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hα
    exact BC.LftVar.LC_ofOpt [] a
  · intro τ hτ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact ((hc j (hlen ▸ hj)).closed_iff hD).mp
      (BC.Values.LC_iff.mp hτs _ (List.getElem_mem _))

/-- Reading back the coerced lifetime arguments of an LLBCα ADT. -/
private theorem map_toFree?_coe (αs : List (Option Lifetime)) :
    (αs : List (Option BC.LftVar)).map BC.LftVar.toFree? = αs := by
  rw [coeLft_eq_map, List.map_map]
  simp only [Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id']

/-- An endable, live type is its own endable source. -/
private theorem BCValueEndableSource_of_endable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hend : τ.Endable D Δ.toBC (Γ.killSet Alpha)) (hlive : τ.AllValidLifetimes Γ) :
    BCValueEndableSource D Δ Γ Alpha τ :=
  ⟨∅, τ, BC.ExtSubtype.refl_ext τ, .inl ⟨hend, hlive⟩⟩

/-- Extended forgettability in a context binding and consuming nothing, at any innermost
    forgotten borrow, is an endable source. -/
private theorem BCValueEndableSource_of_extForgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Γe : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hP : Γe.Plain) (hctx : Γe.ctx = (Γ.killSet Alpha : BC.LftCtx))
    (h : BC.ExtForgettable D Δ.toBC Γe μ Α inside τ) :
    BCValueEndableSource D Δ Γ Alpha τ := by
  have he : Γe = .ext (Γ.killSet Alpha) := hctx ▸ hP.eq_ext
  subst he
  exact ⟨Α, τ, BC.ExtSubtype.refl_ext τ, .inr ⟨inside, h.mu_plain ⟨rfl, rfl⟩ none⟩⟩

private theorem BCValueEndableSource_of_forgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) :
    BCValueEndableSource D Δ Γ Alpha τ :=
  BCValueEndableSource_of_extForgettable ⟨rfl, rfl⟩ rfl (BC.Forgettable.toExt h)

/-- Endable sources compose with regular-mode extended subtyping in `ext(Γ.killSet Alpha)`. -/
private theorem BCValueEndableSource_mono_ext {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Α₁ : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hsub : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) Α₁ .regular τ₀ τ₁)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ₁) :
    BCValueEndableSource D Δ Γ Alpha τ₀ := by
  obtain ⟨Α₂, τ₂, h₁₂, hend⟩ := hsource
  refine ⟨Α₁ ∪ Α₂, τ₂, .transRule (v₁ := τ₁) ?_ ?_, ?_⟩
  · rw [BC.ExtLftCtx.seal_ext]
    exact hsub.retarget_alpha (fun _ hβ => Or.inr (Or.inl (Finset.subset_union_left hβ)))
  · rw [BC.ExtLftCtx.seal_ext]
    exact h₁₂.retarget_alpha (fun _ hβ => Or.inr (Or.inl (Finset.subset_union_right hβ)))
  · rcases hend with h | ⟨inside, hf⟩
    · exact .inl h
    · exact .inr ⟨inside, hf.mono_alpha Finset.subset_union_right⟩

/-- Endable sources compose with plain subtyping in the killed context. -/
private theorem BCValueEndableSource_mono {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Α₁ : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α₁ τ₀ τ₁)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ₁) :
    BCValueEndableSource D Δ Γ Alpha τ₀ :=
  BCValueEndableSource_mono_ext (BC.Subtype.toExt hsub) hsource

private def BCValueChildSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .lit _ => True
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ =>
      BCValueEndableSource D Δ Γ Alpha τ₀ ∧
        BCValueEndableSource D Δ Γ Alpha τ₁
  | .var _ => True
  | .tuple τs =>
      ∀ i (hi : i < τs.length),
        BCValueEndableSource D Δ Γ Alpha τs[i]
  /- `BC.Value.Endable`'s mutable-borrow clause recurses into the current
     type *unconditionally*, so the child of a borrow always has a genuine
     endable source and no `∨ Γ' ⊢ τ_c ≤ τ_p` escape hatch is needed by any
     producer. -/
  | .mutBorrow _ _ τ_c =>
      BCValueEndableSource D Δ Γ Alpha τ_c
  | .shrBorrow _ _ => True
  | .mutLoan _ τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  | .shrLoan _ τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  | .resLoan α _ current _ future =>
      BCValueEndableSource D Δ Γ Alpha current ∧
        (BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) →
          BCValueEndableSource D Δ Γ Alpha future)
  | .resBorrow _ promise _ _ =>
      BCValueEndableSource D Δ Γ Alpha promise
  | .box τ =>
      BCValueEndableSource D Δ Γ Alpha τ
  /- A folded ADT exposes no BC child directly: `BC.Access` never descends into
     one. What a `Read` does reach are the *declared* field types at the ADT's
     type arguments, which is what an LLBCα field value is typed against.
     The clause is only claimed for a closed ADT (lifetime and type arguments):
     forgettability and endability of the instantiated field types need it
     (`TypeDecl.fieldTypes_forgettable_exists`, `TypeDecl.fieldTypes_endable_equivWF_exists`).
     The existential lifetimes of the constructor, if any, are instantiated by lifetimes
     hidden in the killed context (as the hidden list of a folded ADT value is), which
     endability of the instantiated field types needs live. -/
  | .adt T βs τs' =>
      (BC.Value.adt T βs τs').Closed →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (n : Nat) (γs : List (Option Lifetime)),
          (T_d.ctorExists n = [] ∨ γs.length = (T_d.ctorExists n).length ∧
            ∀ γ ∈ γs, ∃ a, γ = some a ∧ a ∈ (Γ.killSet Alpha).hidden) →
          ∀ (k : Nat)
          (hk : k < (T_d.fieldTypes n (βs.map BC.LftVar.toFree?) τs' γs).length),
          BCValueEndableSource D Δ Γ Alpha
            (T_d.fieldTypes n (βs.map BC.LftVar.toFree?) τs' γs)[k]
  | .cons _ _ _ υs =>
      ∀ k (hk : k < υs.length),
        BCValueEndableSource D Δ Γ Alpha υs[k]
  | .bot _ => True
  | .fnPtr _ _ _ _ => True

private theorem BCValueChildSources.symbolic_iff {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {s : SymbolId} {τ : BC.Literal.Ty} :
    BCValueChildSources D Δ Γ Alpha (.symbolic s τ) ↔ True := Iff.rfl

private theorem BCValueChildSources.ifThenElse_iff {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {s : SymbolId} {τ₀ τ₁ : BC.Value} :
    BCValueChildSources D Δ Γ Alpha (.ifThenElse s τ₀ τ₁) ↔
      BCValueEndableSource D Δ Γ Alpha τ₀ ∧
        BCValueEndableSource D Δ Γ Alpha τ₁ := Iff.rfl

private theorem fieldTypes_eq_nil {T_d : BC.TypeDecl} {n : Nat}
    (hn : T_d.constructors.length ≤ n)
    {αs γs : List (Option Lifetime)} {τs : List BC.Value} :
    T_d.fieldTypes n αs τs γs = [] := by
  simp [BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
    List.getElem?_eq_none hn]

/-- An extended-forgettable type, in a context binding and consuming nothing, has endable-source
    children: the premises of the ExtForgettable rules forget the children in contexts that
    still bind and consume nothing (the innermost forgotten borrow is then irrelevant), and the
    declared field types of a forgettable ADT are forgettable (`ExtForgettable.adt_fieldTypes`). -/
private theorem BCValueChildSources_of_extForgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Γe : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed) (hwfτ : BC.Value.WellFormedL D Δ.toBC τ)
    (hP : Γe.Plain) (hctx : Γe.ctx = (Γ.killSet Alpha : BC.LftCtx))
    (hforget : BC.ExtForgettable D Δ.toBC Γe μ Α inside τ) :
    BCValueChildSources D Δ Γ Alpha τ := by
  have hf₀ := hforget
  have he : Γe = .ext (Γ.killSet Alpha) := hctx ▸ hP.eq_ext
  /- A folded ADT: its declared field types are forgettable, by ExtForgettable-Adt or -Struct. -/
  have hadt : ∀ {T : String} {αs : List (Option Lifetime)} {τs : List BC.Value},
      τ = .adt T (αs.map BC.LftVar.ofOpt) τs → BCValueChildSources D Δ Γ Alpha τ := by
    intro T αs τs hτ
    subst hτ he
    intro hlc T_d hd n γs _ k hk
    simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
    exact BCValueEndableSource_of_extForgettable ⟨rfl, rfl⟩ rfl
      (BC.ExtForgettable.adt_fieldTypes hD hd (hwfτ.toWF hlc) hf₀ n none (List.getElem_mem hk))
  cases hforget with
  | var hv _ => subst hv; trivial
  | lit hv => subst hv; trivial
  | shrBorrow hv _ => subst hv; trivial
  | bot hv => subst hv; trivial
  | fnPtr hv _ => subst hv; trivial
  | symbolic hv => subst hv; trivial
  | box hv h =>
      subst hv
      exact BCValueEndableSource_of_extForgettable hP hctx h
  | ifThenElse hv h₀ h₁ =>
      subst hv
      exact ⟨BCValueEndableSource_of_extForgettable hP hctx h₀,
        BCValueEndableSource_of_extForgettable hP hctx h₁⟩
  | tuple hv hsplit hlenΓ hfields =>
      subst hv
      intro i hi
      exact BCValueEndableSource_of_extForgettable (hP.split hsplit i (hlenΓ ▸ hi))
        ((hsplit.ctx_eq i (hlenΓ ▸ hi)).trans hctx) (hfields i hi)
  | mutLoan hv _ h _ =>
      subst hv
      exact BCValueEndableSource_of_extForgettable hP.sealed hctx h
  | shrLoan hv _ h _ =>
      subst hv
      exact BCValueEndableSource_of_extForgettable (hP.restrict _) hctx h
  | mutBorrow hv _ _ h =>
      subst hv
      exact BCValueEndableSource_of_extForgettable hP hctx h
  | resBorrow hv h =>
      subst hv
      exact BCValueEndableSource_of_extForgettable hP hctx (BC.ExtForgettable.mutBorrow_inv' h).2
  | resLoan hv hb hl =>
      subst hv
      exact ⟨BCValueEndableSource_of_extForgettable hP hctx (BC.ExtForgettable.mutBorrow_inv' hb).2,
        fun _ => BCValueEndableSource_of_extForgettable hP.sealed hctx
          (BC.ExtForgettable.mutLoan_inv' hl)⟩
  | adt hv _ _ _ _ _ _ _ => exact hadt hv
  | cons hv _ _ _ _ hsplit hlenΓ hfields =>
      subst hv
      intro k hk
      exact BCValueEndableSource_of_extForgettable (hP.split hsplit k (hlenΓ ▸ hk))
        ((hsplit.ctx_eq k (hlenΓ ▸ hk)).trans hctx) (hfields k hk)
  | consExists hv _ _ _ _ _ hγ _ hΓ' hsplit hlenΓ hfields =>
      subst hv
      obtain rfl := hP.nil_of_subset hγ
      intro k hk
      have hP' : ((Γe.withExists (Γe.exists \ ([] : List Lifetime).toFinset)).extendC
          (BC.LftOptConstraint.leEach μ [])).Plain := (hP.withExists_diff _).extendC _
      have hc' : ((Γe.withExists (Γe.exists \ ([] : List Lifetime).toFinset)).extendC
          (BC.LftOptConstraint.leEach μ [])).ctx = (Γ.killSet Alpha : BC.LftCtx) := by
        simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withExists]
        rw [← hctx]
        exact BC.LftCtx.extend_nil_leEach_none Γe.ctx []
      subst hΓ'
      exact BCValueEndableSource_of_extForgettable (hP'.split hsplit k (hlenΓ ▸ hk))
        ((hsplit.ctx_eq k (hlenΓ ▸ hk)).trans hc') (hfields k hk)
  | struct hv _ _ _ _ _ _ _ _ _ _ _ => exact hadt hv

private theorem BCValueChildSources_of_forgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormedL D Δ.toBC τ)
    (hforget :
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) :
    BCValueChildSources D Δ Γ Alpha τ :=
  BCValueChildSources_of_extForgettable hD hwfτ ⟨rfl, rfl⟩ rfl (BC.Forgettable.toExt hforget)

/-- **A type that is itself endable and live has endable-source children.**

    This is the base of the development: the case of
    `BCValueEndableSource_childSources` where the type is its own endable
    source. -/
private theorem endable_live_childSources {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {τ : BC.Value} (hwfS : BC.Value.WellFormedL D Δ.toBC τ)
    (hend : τ.Endable D Δ.toBC (Γ.killSet Alpha)) (hlive : τ.AllValidLifetimes Γ) :
    BCValueChildSources D Δ Γ Alpha τ := by
  cases hend with
  | lit hv => subst hv; trivial
  | var hv => subst hv; trivial
  | symbolic hv => subst hv; trivial
  | fnPtr hv => subst hv; trivial
  | bot hv => subst hv; trivial
  | shrBorrow hv => subst hv; trivial
  | ifThenElse hv h₀ h₁ =>
      subst hv
      rw [BC.Value.AllValidLifetimes_ifThenElse] at hlive
      exact ⟨BCValueEndableSource_of_endable h₀ hlive.1,
        BCValueEndableSource_of_endable h₁ hlive.2⟩
  | resLoan hv hc hf _ =>
      subst hv
      rw [BC.Value.AllValidLifetimes_resLoan] at hlive
      exact ⟨BCValueEndableSource_of_endable hc hlive.2.2.2.1,
        fun _ => BCValueEndableSource_of_endable hf hlive.2.2.2.2⟩
  | resBorrow hv hp _ =>
      subst hv
      rw [BC.Value.AllValidLifetimes_resBorrow] at hlive
      exact BCValueEndableSource_of_endable hp hlive.2.2.1
  | tuple hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_tuple] at hlive
      intro i hi
      exact BCValueEndableSource_of_endable (h i hi) (hlive _ (List.getElem_mem hi))
  | mutBorrow hv _ hc =>
      subst hv
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hlive
      /- The recursion into the current type is unconditional, so the
         `endable-source` disjunct is available whether or not the borrow is
         pending. -/
      exact BCValueEndableSource_of_endable hc hlive.2.2
  | mutLoan hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_mutLoan] at hlive
      exact BCValueEndableSource_of_endable h hlive.2
  | shrLoan hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_shrLoan] at hlive
      exact BCValueEndableSource_of_endable h hlive.2
  | box hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_box] at hlive
      exact BCValueEndableSource_of_endable h hlive
  | cons hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_cons] at hlive
      intro k hk
      exact BCValueEndableSource_of_endable (h k hk) (hlive _ (List.getElem_mem hk))
  | adtPending hv _ _ hf =>
      subst hv
      exact BCValueChildSources_of_forgettable hD hwfS hf
  | @adt _ T T_de αs τs hv hde hp hsel =>
      subst hv
      rw [BC.Value.AllValidLifetimes_adt] at hlive
      obtain ⟨⟨T_dw, hdw, hlenα, hlenτ⟩, _⟩ := BC.Value.WellFormedL.adt_iff.mp hwfS
      obtain rfl := hde.unique hdw
      intro hlc T_d hd n γs hγ k hk
      obtain rfl := hde.unique hd
      obtain ⟨⟨T_dw', hdw', -, -⟩, hwτ, -⟩ :=
        BC.Value.WellFormed.adt_iff.mp (hwfS.toWF hlc)
      obtain rfl := hde.unique hdw'
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      have hαs : ∀ α ∈ αs, BC.LftLiveOpt Γ α := fun α hα =>
        BC.LftLiveOptV_ofOpt.mp (hlive.1 _ (List.mem_map_of_mem hα))
      rcases hγ with hex | ⟨hlenγ, hγ⟩
      case inl =>
        obtain ⟨τ', heq, he, hl⟩ :=
          BC.TypeDecl.fieldTypes_endable_equivWF hD hd (by simpa using hlenα) hlenτ hp hsel hαs
            (BC.Values.allValid_iff.mpr hlive.2) n hex (List.getElem_mem hk)
        exact BCValueEndableSource_mono heq.1 (BCValueEndableSource_of_endable he hl)
      case inr =>
        obtain ⟨τ', heq, he, hl⟩ :=
          BC.TypeDecl.fieldTypes_endable_equivWF_exists hD hd (by simpa using hlenα) hlenτ hp
            hsel hαs (BC.Values.allValid_iff.mpr hlive.2) n hlenγ
            (fun γ hγm => by
              obtain ⟨a, rfl, ha⟩ := hγ γ hγm
              exact (LftCtx.killSet_hidden_live ha).1)
            (fun γ hγm => by
              obtain ⟨a, rfl, ha⟩ := hγ γ hγm
              exact (LftCtx.killSet_hidden_live ha).2) (List.getElem_mem hk)
        exact BCValueEndableSource_mono heq.1 (BCValueEndableSource_of_endable he hl)

/-! ### Closing `BCValueChildSources` under loan unwrapping

`BCValueEndableSource` composes along subtyping (`BCValueEndableSource_mono`)
but does not decompose; `BCValueChildSources` decomposes but does not compose.
Their conjunction is still not preserved by `Subtype-MutableLoan-Same` and
`-SharedLoan-Right`, which unwrap the *target* from `loan α τ'` to `τ'`: the
target's own child clause is `BCValueEndableSource τ'`, and the induction
hypothesis wants `BCValueChildSources τ'`.

`BCValueDeepSources` closes the predicate under exactly that unwrapping, and is
what makes the transport compositional — `Subtype-Trans` composes because the
*conclusion* is deep too. -/

private def BCValueDeepSources
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .mutLoan α τ =>
      BCValueChildSources D Δ Γ Alpha (.mutLoan α τ) ∧
        BCValueDeepSources D Δ Γ Alpha τ
  | .shrLoan α τ =>
      BCValueChildSources D Δ Γ Alpha (.shrLoan α τ) ∧
        BCValueDeepSources D Δ Γ Alpha τ
  | τ@(.resLoan α _ _ _ future) =>
      BCValueChildSources D Δ Γ Alpha τ ∧
        (BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) →
          BCValueDeepSources D Δ Γ Alpha future)
  | τ => BCValueChildSources D Δ Γ Alpha τ

/-- The reflexive unwrapping. -/
private theorem BCValueDeepSources.childSources {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ : BC.Value}, BCValueDeepSources D Δ Γ Alpha τ →
      BCValueChildSources D Δ Γ Alpha τ := by
  intro τ h
  match τ with
  | .mutLoan _ _ => exact h.1
  | .shrLoan _ _ => exact h.1
  | .resLoan .. => exact h.1
  | .lit _ | .symbolic .. | .ifThenElse .. | .var _ | .tuple _ | .mutBorrow .. | .shrBorrow ..
  | .box _ | .adt .. | .cons .. | .bot _ | .resBorrow .. | .fnPtr .. => exact h

/-- A loan payload is below the loan, so anything the loan is below, the payload
    is below too. -/
private theorem BC.Subtype.le_mutLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (α : Option Lifetime) (τ : BC.Value) :
    BC.Subtype D Δ.toBC Γ Α τ (.mutLoan α τ) :=
  .mutLoanSame rfl rfl (.refl rfl)

private theorem BC.Subtype.le_shrLoan {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (α : Option Lifetime) (τ : BC.Value) :
    BC.Subtype D Δ.toBC Γ Α τ (.shrLoan α τ) :=
  .shrLoanRight rfl rfl (.refl rfl)

/-- **Entry**: an endable, live type is deeply sourced. Both `Endable` and
    `AllValidLifetimes` are transparent through loan wrappers. -/
private theorem endable_live_deepSources {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value}, BC.Value.WellFormedL D Δ.toBC τ →
      τ.Endable D Δ.toBC (Γ.killSet Alpha) → τ.AllValidLifetimes Γ →
      BCValueDeepSources D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro hwf hend hlive
      have hlive_u := BC.Value.AllValidLifetimes_resLoan.mp hlive
      have hwf_f := (BC.Value.WellFormedL.resLoan_iff.mp hwf).2.2.2.2
      have hend' := hend
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      obtain ⟨b, rfl, -⟩ := hlive_u.2.1
      exact ⟨endable_live_childSources hD hwf hend' hlive,
        fun _ => ihf hwf_f (BC.Value.Endable_resLoan.mp hend).2.1 hlive_u.2.2.2.2⟩
  | resBorrow α p β f ihp ihf =>
      intro hwf hend hlive
      exact endable_live_childSources hD hwf hend hlive
  | mutLoan α τ ih =>
      intro hwf hend hlive
      have hlive_u := BC.Value.AllValidLifetimes_mutLoan.mp hlive
      have hend' := hend
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      exact ⟨endable_live_childSources hD hwf hend' hlive,
        ih (BC.Value.WellFormedL.mutLoan_iff.mp hwf) (BC.Value.Endable_mutLoan.mp hend)
          hlive_u.2⟩
  | shrLoan α τ ih =>
      intro hwf hend hlive
      have hlive_u := BC.Value.AllValidLifetimes_shrLoan.mp hlive
      have hend' := hend
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      exact ⟨endable_live_childSources hD hwf hend' hlive,
        ih (BC.Value.WellFormedL.shrLoan_iff.mp hwf) (BC.Value.Endable_shrLoan.mp hend)
          hlive_u.2⟩
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _
  | var _ | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro hwf hend hlive
      exact endable_live_childSources hD hwf hend hlive

/-- An extended-forgettable type, in a context binding and consuming nothing, is deeply
    sourced: ExtForgettable-MutableLoan and -SharedLoan carry forgettability of the payload. -/
private theorem BCValueDeepSources_of_forgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value} {Γe : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool},
      BC.Value.WellFormedL D Δ.toBC τ → Γe.Plain → Γe.ctx = (Γ.killSet Alpha : BC.LftCtx) →
      BC.ExtForgettable D Δ.toBC Γe μ Α inside τ →
      BCValueDeepSources D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro Γe μ Α inside hwf hP hctx hf
      have hwf_f : BC.Value.WellFormedL D Δ.toBC f := by
        simp only [BC.Value.WellFormedL] at hwf
        exact hwf.2.2.2.2
      exact ⟨BCValueChildSources_of_extForgettable hD hwf hP hctx hf, fun _ =>
        ihf hwf_f hP.sealed hctx (BC.ExtForgettable.mutLoan_inv' (BC.ExtForgettable.resLoan_inv' hf))⟩
  | mutLoan α τ ih =>
      intro Γe μ Α inside hwf hP hctx hforget
      have hwf' := hwf
      rw [BC.Value.WellFormedL.mutLoan_iff] at hwf'
      exact ⟨BCValueChildSources_of_extForgettable hD hwf hP hctx hforget,
        ih hwf' hP.sealed hctx (BC.ExtForgettable.mutLoan_inv' hforget)⟩
  | shrLoan α τ ih =>
      intro Γe μ Α inside hwf hP hctx hforget
      have hwf' := hwf
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwf'
      refine ⟨BCValueChildSources_of_extForgettable hD hwf hP hctx hforget, ?_⟩
      cases hforget with
      | shrLoan hv _ hinner _ =>
          injection hv with _ hτ
          subst hτ
          exact ih hwf' (hP.restrict _) hctx hinner
      | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
      | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
      | symbolic hv | ifThenElse hv => cases hv
  | resBorrow _ _ _ _ _ _ | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _
  | var _ | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro Γe μ Α inside hwf hP hctx hforget
      exact BCValueChildSources_of_extForgettable hD hwf hP hctx hforget

set_option maxHeartbeats 1000000 in
/-- **Deep sourcing is preserved by going down a trans-free extended subtyping** (regular mode,
    in `ext(Γ.killSet Alpha)`).

    The conclusion is deep as well as the hypothesis; that is what lets
    `Subtype-MutableLoan-Same` and `-SharedLoan-Right` hand the unwrapped
    target to the induction hypothesis. The induction is over the trans-free
    normal form so that every intermediate target is a component of the
    original one: a folded ADT target's lifetime arguments are then closed, as its
    `BCValueChildSources` clause requires. -/
private theorem BCValueDeepSources_of_subtypeTF {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {source target : BC.Value}
    {Α₁ : BC.LftSet}
    (hsub : BC.ExtSubtypeTF D Δ.toBC (Γ.killSet Alpha) Α₁ source target) :
    BCValueEndableSource D Δ Γ Alpha target →
    BCValueDeepSources D Δ Γ Alpha target →
    BC.Value.WellFormedL D Δ.toBC source → source.ClosedIn [] →
    BCValueDeepSources D Δ Γ Alpha source := by
  refine BC.ExtSubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = (Γ.killSet Alpha : BC.LftCtx) →
      BCValueEndableSource D Δ Γ Alpha target →
      BCValueDeepSources D Δ Γ Alpha target →
      BC.Value.WellFormedL D Δ.toBC source → source.ClosedIn [] →
      BCValueDeepSources D Δ Γ Alpha source)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant hsub rfl
  case refl =>
      intro Γ₀ Α₀ v₀ τ he hctx hes hds hwf hlS
      subst he
      exact hds
  case literalValue | symbolicElim | symbolicSubtype | symbolicLeft | shrBorrow | fnPtr =>
      intros
      subst_vars
      trivial
  case ifThenElse =>
      intro Γ₀ Α v w τ₀ τ₁ τ'₀ τ'₁ s hv hw h₀ h₁ ih₀ ih₁ hctx hes hds hwf hlS
      subst Γ₀; subst v; subst w
      exact ⟨BCValueEndableSource_mono_ext h₀.toExtSubtype hds.1,
        BCValueEndableSource_mono_ext h₁.toExtSubtype hds.2⟩
  case resLoan =>
      intro Γ₀ Α v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf _ ihp ihc ihf
        hctx hes hds hw hlS
      subst Γ₀; subst v; subst w
      simp only [BC.Value.WellFormedL] at hw
      refine ⟨⟨BCValueEndableSource_mono_ext hc.toExtSubtype hds.1.1, ?_⟩, ?_⟩
      · intro hd
        rw [BC.LftVar.toFree?_monadLift] at hd
        have hd' : BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? (BC.LftVar.ofOpt α')) := by
          rw [BC.LftVar.toFree?_ofOpt]
          exact .leDead hd ha
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hd'
        exact BCValueEndableSource_mono_ext hf.toExtSubtype (hds.1.2 hd')
      · intro hd
        rw [BC.LftVar.toFree?_monadLift] at hd
        have hd' : BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? (BC.LftVar.ofOpt α')) := by
          rw [BC.LftVar.toFree?_ofOpt]
          exact .leDead hd ha
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hd'
        exact ihf rfl (hds.1.2 hd') (hds.2 hd') hw.2.2.2.2 (by lcv_close)
  case resBorrow =>
      intro Γ₀ Α v w α α' β β' p p' f f' hs ht ha hb hp hf _ ihp ihf hctx hes hds hw hlS
      subst Γ₀; subst v; subst w
      exact BCValueEndableSource_mono_ext hp.toExtSubtype hds
  case resLoanLeft =>
      intro Γ₀ Α v w α β p c f e hs hpc hcf hce hcompat hguard hrest _ ih
        hctx hes hds hw hlS
      subst Γ₀; subst v
      simp only [BC.Value.WellFormedL] at hw
      have hdl := ih rfl hes hds
        (BC.Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) (by lcv_close)
      have hcur := (BC.ExtForgettable.mutBorrow_inv' (β := none) hguard).2
      exact ⟨⟨BCValueEndableSource_mono_ext hce
        (BCValueEndableSource_of_extForgettable ⟨rfl, rfl⟩ rfl hcur), fun _ => hdl.1⟩,
        fun _ => hdl.2⟩
  case resBorrowLeft =>
      intro Γ₀ Α v w α β p f hs hd hrest ih hctx hes hds hw hlS
      subst Γ₀; subst v
      exact ih rfl hes hds
        (((BC.SubtypeM.resBorrowActivate (Α := ∅) (m := .regular) rfl rfl (by decide)
            hd).wellFormedL_iff
            hD).mp hw)
        (by lcv_close)
  case resLoanRight =>
      intro Γ₀ Α v w α β p c f ht hd hpc hcf hrest hwpR hwcR ih hctx hes hds hw hlS
      subst Γ₀; subst w
      exact ih rfl
        (BCValueEndableSource_mono_ext
          (BC.ExtSubtypeTF.resLoanRight (Α := ∅) rfl hd hpc hcf (.refl rfl) hwpR
            hwcR).toExtSubtype hes)
        ⟨hds.1.2 (by rwa [BC.LftVar.toFree?_monadLift]),
          hds.2 (by rwa [BC.LftVar.toFree?_monadLift])⟩ hw hlS
  case resBorrowRight =>
      intro Γ₀ Α v w α β p f ht hrest _ ih hctx hes hds hw hlS
      subst Γ₀; subst w
      exact ih rfl
        (BCValueEndableSource_mono (BC.SubtypeM.resBorrowRight (Α := ∅) rfl rfl) hes)
        hds hw hlS
  case mutBorrow =>
      intro Γ₀ Α₀ source target α β τ_p τ'_p τ_c τ'_c
        hsource htarget hle hpromise hcurrent _
        ihPromise ihCurrent hctx hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      exact BCValueEndableSource_mono_ext hcurrent.toExtSubtype hcs
  case mutLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono_ext hinner.toExtSubtype hcs,
        ih rfl hcs hdeep hwfS (by lcv_close)⟩
  case shrLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono_ext hinner.toExtSubtype hcs,
        ih rfl hcs hdeep hwfS (by lcv_close)⟩
  case shrLoanSubsumed =>
      intro Γ₀ Α₀ v₀ v₁ α β τ τ' hsource htarget hmem hle hinner ih
        hctx hes hds hwfS hlS
      subst Γ₀; subst v₀; subst v₁
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono_ext hinner.toExtSubtype hes,
        ih rfl hes hds hwfS (by lcv_close)⟩
  case box =>
      intro Γ₀ Α₀ source target τ τ' hsource htarget hinner ih
        hctx hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      exact BCValueEndableSource_mono_ext hinner.toExtSubtype hcs
  case tuple =>
      intro Γ₀ Α₀ source target τs τs' hsource htarget hlen hcomponents ih
        hctx hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      intro i hi
      exact BCValueEndableSource_mono_ext (hcomponents i hi).toExtSubtype (hcs i (by omega))
  case bot =>
      intro Γ₀ Α₀ source target τ τ_b hsource htarget hforget hcompat _
        hctx hes hds hwfS hlS
      subst Γ₀; subst source
      exact BCValueDeepSources_of_forgettable hD hwfS ⟨rfl, rfl⟩ rfl hforget
  case mutLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner hforget
        ihInner hctx hes hds hwfS hlS
      subst Γ₀; subst source
      exact BCValueDeepSources_of_forgettable hD hwfS ⟨rfl, rfl⟩ rfl hforget
  case mutLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      rw [BC.Value.WellFormedL.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono_ext hinner.toExtSubtype hes,
        ih rfl hes hds hwfS (by lcv_close)⟩
  case shrLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono_ext hinner.toExtSubtype hes,
        ih rfl hes hds hwfS (by lcv_close)⟩
  case mutLoanSame =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih
        hctx hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      simp only [BCValueChildSources] at hcs
      exact ih rfl hcs hdeep hwfS (by lcv_close)
  case shrLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih
        hctx hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      simp only [BCValueChildSources] at hcs
      exact ih rfl hcs hdeep hwfS (by lcv_close)
  case adt =>
      intro Γ₀ Α₀ source target T T_d αs αs' τs τs' hsource htarget hdB hlenα
        hlft hlenτ hargsTF hcall hwTa hwSa ihArgs hctx hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      have hview : BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) Α₀ .regular
          (.adt T (αs.map BC.LftVar.ofOpt) τs) (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
        (BC.ExtSubtypeTF.adt rfl rfl hdB hlenα hlft hlenτ hargsTF hcall hwTa hwSa).toExtSubtype
      obtain ⟨⟨T_dw, hdw, _, hlenτd⟩, -⟩ := BC.Value.WellFormedL.adt_iff.mp hwfS
      obtain rfl := hdB.unique hdw
      have hcS : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed := hlS
      have hcT : (BC.Value.adt T (αs'.map BC.LftVar.ofOpt) τs').Closed :=
        (hview.closed_iff hD).mp hcS
      have hsrcW := hwfS.toWF hlS
      have hargsF : (∀ v ∈ τs, v.WellFormed D Δ.toBC) ∧ ∀ v ∈ τs', v.WellFormed D Δ.toBC :=
        ⟨(BC.Value.WellFormed.adt_iff.mp hsrcW).2.1,
          (BC.Value.WellFormed.adt_iff.mp (hview.wf_fwd hD hsrcW)).2.1⟩
      have hτ : ∀ j (hj : j < τs.length), BC.ExtSubtypeV D Δ.toBC (.ext (Γ.killSet Alpha))
          (T_d.extAdtMode j .regular) (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj)) := by
        intro j hj
        unfold BC.TypeDecl.extAdtMode
        split
        · exact (hcall j hj ‹_›).toExtV
        · exact (hargsTF j hj).toExtSubtypeV
      rintro - T_dg hdg n γs hγ k hk
      obtain rfl := hdg.unique hdB
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      have hk' : k < (T_dg.fieldTypes n αs' τs' γs).length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
      exact BCValueEndableSource_mono_ext
        (BC.TypeDecl.fieldTypes_extSubtype_regular (Α := Α₀) hD hdg γs hlenα hlft hlenτd
          hlenτ hτ hargsF.1 hargsF.2 k hk)
        (hcs hcT T_dg hdg n γs hγ k hk')
  case cons =>
      intro Γ₀ Α₀ source target T n τs τs' υs υs' hsource htarget
        hlenτ hcompat hlen hcomponents _ ihComponents hctx hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      intro k hk
      exact BCValueEndableSource_mono_ext (hcomponents k hk).toExtSubtype (hcs k (by omega))
  case consAdt =>
      intro Γ₀ Α₀ source target T T_d n αs' τs τs' υs τf hsource htarget
        hdB hlenα hlenτ hcompat hwT hn hex hτf hlenυ hcomponents ihComponents
        hctx hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      rw [BC.Value.WellFormedL.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono_ext (hcomponents k hk).toExtSubtype
        (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.1) T_d hdB n [] (.inl hex) k (by omega))
  case adtStruct =>
      intro Γ₀ Α₀ source target T T_d αs τs τs' υs τf hsource htarget hdB
        hlenα hone hex0 hlenτ hcompat hτf hlenυ hcomponents _ _ ihComponents
        hctx hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rintro - T_dg hdg n γs - k hk
      obtain rfl := hdB.unique hdg
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      by_cases hn0 : n = 0
      · subst hn0
        have hγ : T_d.fieldTypes 0 αs τs γs = T_d.fieldTypes 0 αs τs [] := by
          rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0,
            BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0]
        have hk₀ : k < (T_d.fieldTypes 0 αs τs []).length := hγ ▸ hk
        rw [List.getElem_of_eq hγ hk]
        have hkυ : k < υs.length := by omega
        exact BCValueEndableSource_mono_ext (hcomponents k hk₀).toExtSubtype (hcs k hkυ)
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case adtStructAdt =>
      intro Γ₀ Α₀ source target T T_d αs αs' τs τs' hsource htarget hdB hone hex0
        hlenα hlenα' hlenτ hcompat hwT hfields _ ihFields hctx hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      rintro - T_dg hdg n γs - k hk
      obtain rfl := hdB.unique hdg
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      by_cases hn0 : n = 0
      · subst hn0
        have hγ : T_d.fieldTypes 0 αs τs γs = T_d.fieldTypes 0 αs τs [] := by
          rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0,
            BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0]
        have hk₀ : k < (T_d.fieldTypes 0 αs τs []).length := hγ ▸ hk
        rw [List.getElem_of_eq hγ hk]
        have hk' : k < (T_d.fieldTypes 0 αs' τs' []).length := by
          simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk₀
        exact BCValueEndableSource_mono_ext (hfields k hk₀).toExtSubtype
          (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.2) T_d hdB 0 [] (.inl hex0) k hk')
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case covariant | contravariant | invariant => intros; trivial

private theorem BCValueEndableSource_childSources {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormedL D Δ.toBC τ) (hτl : τ.ClosedIn [])
    (hsource : BCValueEndableSource D Δ Γ Alpha τ) :
    BCValueChildSources D Δ Γ Alpha τ := by
  obtain ⟨Α₂, target, hsub, hend⟩ := hsource
  have hwfTarget : BC.Value.WellFormedL D Δ.toBC target :=
    (hsub.wellFormedL_iff hD hτl).mp hwfτ
  have hTF := BC.ExtSubtype.toExtTransFreeRec hD (hwfτ.toWF hτl) hsub
  have hes : BCValueEndableSource D Δ Γ Alpha target := ⟨Α₂, target, BC.ExtSubtype.refl_ext _, hend⟩
  rcases hend with ⟨hend, hlive⟩ | ⟨inside, hforget⟩
  · exact (BCValueDeepSources_of_subtypeTF hD hTF hes
      (endable_live_deepSources hD hwfTarget hend hlive) hwfτ hτl).childSources
  · exact (BCValueDeepSources_of_subtypeTF hD hTF hes
      (BCValueDeepSources_of_forgettable hD hwfTarget ⟨rfl, rfl⟩ rfl hforget) hwfτ hτl).childSources

private theorem BCValueEndableSource_mutBorrow_current {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hD : D.WellFormed)
    (hwf : BC.Value.WellFormedL D Δ.toBC (.mutBorrow α τ_p τ_c))
    (hl : (BC.Value.mutBorrow α τ_p τ_c).ClosedIn [])
    (hsource :
      BCValueEndableSource D Δ Γ Alpha
        (.mutBorrow α τ_p τ_c)) :
    BCValueEndableSource D Δ Γ Alpha τ_c := by
  exact BCValueEndableSource_childSources hD hwf hl hsource

/-! ### The pending-mutable-borrow variant

`BCValueEndableSource_pending_mutBorrow` picks (by lcv_close) one side of
`BCValueChildSources`'s mutable-borrow disjunction, so it is not a corollary of
`BCValueEndableSource_childSources`. It gets its own — much smaller — deep
predicate: `Value.Endable`'s own mutable-borrow clause is *pending-aware*, and
what survives subtyping is its `Γ'`-dead form, because
`Γ' ⊢ β ≤ α` and `Γ' ⊢ dead(α)` give `Γ' ⊢ dead(β)` outright (`Lft-Le-Dead`).
Every other head carries no information, which is what keeps the induction
short. -/

/-- Killing an already-dead lifetime is a no-op. -/
private theorem killDead_eq_self {Γ₀ : BC.LftCtx}
    {α : Option Lifetime} (hdead : BC.LftDead Γ₀ α) : Γ₀.kill α = Γ₀ := by
  exact BC.LftCtx.kill_eq_of_dead hdead

/-- Killing an already-dead lifetime in a context binding and consuming nothing. -/
private theorem extKill_dead {Γe : BC.ExtLftCtx} (hP : Γe.Plain)
    {α : Option Lifetime} (hdead : BC.LftDead Γe.ctx α) : Γe.kill α = .ext Γe.ctx := by
  rw [hP.eq_ext, BC.ExtLftCtx.kill_ext, killDead_eq_self hdead]
  rfl

/-- An extended subtyping in `ext(Γ₀)` at a set of dead lifetimes holds at `∅`. -/
private theorem extSubtype_empty_alpha {Δ : BC.TyVarCtx} {Γ₀ : BC.LftCtx} {Α : BC.LftSet}
    {a b : BC.Value} (h : BC.ExtSubtype D Δ (.ext Γ₀) Α .regular a b)
    (hd : ∀ β ∈ Α, BC.LftDead Γ₀ β) : BC.ExtSubtype D Δ (.ext Γ₀) ∅ .regular a b :=
  h.change_alpha_ext (fun β hβ => .inr (hd β hβ))

private def BCValueDeadBorrow
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .mutBorrow α τ_p τ_c =>
      BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) →
        BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular τ_c τ_p
  | .mutLoan _ τ => BCValueDeadBorrow D Δ Γ Alpha τ
  | .shrLoan _ τ => BCValueDeadBorrow D Δ Γ Alpha τ
  | .resLoan α p c _ f =>
      (BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) →
        BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular c p ∧
          BC.ExtForgettable D Δ.toBC (.ext (Γ.killSet Alpha)) none ∅ true c) ∧
        (BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) → BCValueDeadBorrow D Δ Γ Alpha f)
  | .resBorrow _ p β f =>
      BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? β) →
        BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular p f
  | _ => True

/-- Endability's pending condition is exactly death in the target context. -/
private theorem endable_live_deadBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value}, τ.WellFormedL D Δ.toBC → τ.Closed →
      τ.Endable D Δ.toBC (Γ.killSet Alpha) → τ.AllValidLifetimes Γ →
      BCValueDeadBorrow D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro hw hcl hend hlive
      have hlive_u := BC.Value.AllValidLifetimes_resLoan.mp hlive
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      obtain ⟨b, rfl, -⟩ := hlive_u.2.1
      have hendf := (BC.Value.Endable_resLoan.mp hend).2.1
      simp only [← BC.LftVar.monadLift_eq_ofOpt] at hw hlive hend hcl
      refine ⟨fun hd => ?_,
        fun _ => ihf (BC.Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2 (by lcv_close)
          hendf hlive_u.2.2.2.2⟩
      rw [BC.LftVar.toFree?_ofOpt] at hd
      obtain ⟨hs, hf⟩ := BC.Value.Endable.resLoan_deadRec hD hw hcl hend hd
      exact ⟨BC.Subtype.toExt hs, BC.Forgettable.toExt hf⟩
  | resBorrow α p β f ihp ihf =>
      intro hw _ hend hlive hd
      have hlive_u := BC.Value.AllValidLifetimes_resBorrow.mp hlive
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      obtain ⟨b, rfl, -⟩ := hlive_u.2.1
      rw [BC.LftVar.toFree?_ofOpt] at hd
      exact BC.Subtype.toExt ((BC.Value.Endable_resBorrow.mp hend).2 hd)
  | mutBorrow α τ_p τ_c _ _ =>
      intro hw _ hend hlive hdead
      obtain ⟨a, rfl, -⟩ := (BC.Value.AllValidLifetimes_mutBorrow.mp hlive).1
      rw [BC.LftVar.toFree?_ofOpt] at hdead
      exact BC.Subtype.toExt ((BC.Value.Endable_mutBorrow.mp hend).1 hdead)
  | mutLoan α τ ih =>
      intro hw hcl hend hlive
      have hlive_u := BC.Value.AllValidLifetimes_mutLoan.mp hlive
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      exact ih (BC.Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close)
        (BC.Value.Endable_mutLoan.mp hend)
        hlive_u.2
  | shrLoan α τ ih =>
      intro hw hcl hend hlive
      have hlive_u := BC.Value.AllValidLifetimes_shrLoan.mp hlive
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      exact ih (BC.Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close)
        (BC.Value.Endable_shrLoan.mp hend)
        hlive_u.2
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _ | var _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro _ _ _ _
      trivial

/-- An extended-forgettable type, in a context binding and consuming nothing, is dead-borrow
    sound: ExtForgettable-MutableBorrow states its subtyping premise at `Γ.kill α`, which a dead
    `α` collapses to `Γ`. -/
private theorem BCValueDeadBorrow_of_forgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ : BC.Value} {Γe : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool},
      Γe.Plain → Γe.ctx = (Γ.killSet Alpha : BC.LftCtx) →
      BC.ExtForgettable D Δ.toBC Γe μ Α inside τ →
      BCValueDeadBorrow D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro Γe μ Α inside hP hctx hf
      cases hf with
      | resLoan hv hb hl =>
          injection hv with hα hp hc hβ hf'
          subst hα hp hc hβ hf'
          obtain ⟨hsub, hfc⟩ := BC.ExtForgettable.mutBorrow_inv' hb
          simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift]
          refine ⟨fun hd => ?_, fun _ => ihf hP.sealed hctx (BC.ExtForgettable.mutLoan_inv' hl)⟩
          rw [← hctx] at hd
          rw [extKill_dead hP hd, hctx] at hsub
          have he : Γe = .ext (Γ.killSet Alpha) := hctx ▸ hP.eq_ext
          subst he
          exact ⟨hsub, (hfc.mu_plain ⟨rfl, rfl⟩ none).change_alpha_inside⟩
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv
      | mutBorrow hv | resBorrow hv | adt hv | cons hv | consExists hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resBorrow α p β f ihp ihf =>
      intro Γe μ Α inside hP hctx hf
      cases hf with
      | resBorrow hv hb =>
          injection hv with hα hp hβ hf'
          subst hα hp hβ hf'
          obtain ⟨hs, -⟩ := BC.ExtForgettable.mutBorrow_inv' hb
          intro hd
          rw [BC.LftVar.toFree?_monadLift] at hd
          rw [← hctx] at hd
          rw [extKill_dead hP hd, hctx] at hs
          exact hs
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv
      | mutBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | mutBorrow α τ_p τ_c _ _ =>
      intro Γe μ Α inside hP hctx hforget hdead
      cases hforget with
      | mutBorrow hv _ hsub _ =>
          injection hv with hα hp hc
          subst hα hp hc
          rw [BC.LftVar.toFree?_monadLift, ← hctx] at hdead
          rw [extKill_dead hP hdead, hctx] at hsub
          exact hsub
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv
      | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | mutLoan α τ ih =>
      intro Γe μ Α inside hP hctx hforget
      exact ih hP.sealed hctx (BC.ExtForgettable.mutLoan_inv' hforget)
  | shrLoan α τ ih =>
      intro Γe μ Α inside hP hctx hforget
      cases hforget with
      | shrLoan hv _ hinner _ =>
          injection hv with _ hτ
          subst hτ
          exact ih (hP.restrict _) hctx hinner
      | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
      | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
      | symbolic hv | ifThenElse hv => cases hv
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _ | var _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro _ _ _ _ _ _ _
      trivial

set_option maxHeartbeats 1000000 in
/-- **Dead-borrow soundness is preserved by going down a trans-free extended subtyping.** The
    induction runs on the trans-free normal form, whose every source is a component of the
    original source and is therefore closed outside its layout annotations, as the
    forgettability transport of a dead reserved loan's current needs. -/
private theorem BCValueDeadBorrow_of_subtypeTF {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {source target : BC.Value}
    {Α₁ : BC.LftSet}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormedL D Δ.toBC) (hsourceL : source.Closed)
    (hsub : BC.ExtSubtypeTF D Δ.toBC (Γ.killSet Alpha) Α₁ source target) :
    BCValueDeadBorrow D Δ Γ Alpha target →
    BCValueDeadBorrow D Δ Γ Alpha source := by
  refine BC.ExtSubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = (Γ.killSet Alpha : BC.LftCtx) →
      source.WellFormedL D Δ.toBC → source.Closed →
      BCValueDeadBorrow D Δ Γ Alpha target →
      BCValueDeadBorrow D Δ Γ Alpha source)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant hsub rfl hsourceWf hsourceL
  case refl =>
      intro Γ₀ Α₀ v₀ τ he _ _ _ hd
      subst he
      exact hd
  case literalValue | symbolicElim | symbolicSubtype | symbolicLeft | shrBorrow | fnPtr
    | ifThenElse | box | tuple | adt | cons | consAdt | adtStruct | adtStructAdt =>
      intros
      subst_vars
      trivial
  case resLoan =>
      intro Γ₀ Α v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf _ ihp ihc ihf
        hctx hw hl hd
      subst Γ₀; subst v; subst w
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      rw [BC.Value.WellFormedL.resLoan_iff] at hw
      refine ⟨?_, ?_⟩
      · intro hdead
        have htarget := hd.1 (.leDead hdead ha)
        have hc0 := extSubtype_empty_alpha hc.toExtSubtype
          (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
        exact ⟨hc0.trans_ext (htarget.1.trans_ext hp.toExtSubtype),
          BC.ExtForgettable.of_extSubtype hD (hw.2.2.2.1.toWF (by lcv_close)) hc0
            (fun _ _ => .inl rfl) htarget.2⟩
      · intro hdead
        exact ihf rfl hw.2.2.2.2 (by lcv_close) (hd.2 (.leDead hdead ha))
  case resBorrow =>
      intro Γ₀ Α v w α α' β β' p p' f f' hs ht ha hb hp hf _ ihp ihf hctx hw hl hd
      subst Γ₀; subst v; subst w
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      intro hdead
      exact (extSubtype_empty_alpha hp.toExtSubtype
        (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)).trans_ext
        ((hd (hdead.leDead hb)).trans_ext hf.toExtSubtype)
  case resLoanLeft =>
      intro Γ₀ Α v w α β p c f e hs hpc hcf hce hcompat hguard hrest _ ih
        hctx hw hl hd
      subst Γ₀; subst v
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      rw [BC.Value.WellFormedL.resLoan_iff] at hw
      have hdl := ih rfl (BC.Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) (by lcv_close) hd
      obtain ⟨hep, hfe⟩ := BC.ExtForgettable.mutBorrow_inv' (β := none) hguard
      rw [BC.ExtLftCtx.kill_ext, killDead_eq_self BC.LftDead.empty] at hep
      refine ⟨fun hdead => ?_, fun _ => hdl⟩
      have hce0 := extSubtype_empty_alpha hce (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
      exact ⟨hce0.trans_ext hep,
        BC.ExtForgettable.of_extSubtype hD (hw.2.2.2.1.toWF (by lcv_close)) hce0
          (fun _ _ => .inl rfl) ((hfe.mu_plain ⟨rfl, rfl⟩ none).change_alpha_inside)⟩
  case resBorrowLeft =>
      intro Γ₀ Α v w α β p f hs hd' hrest ih hctx hw hl hd
      subst Γ₀; subst v
      exact ih rfl
        (((BC.SubtypeM.resBorrowActivate (Α := ∅) (m := .regular) rfl rfl (by decide)
            hd').wellFormedL_iff
            hD).mp hw)
        (by lcv_close) hd
  case resLoanRight =>
      intro Γ₀ Α v w α β p c f ht hd' hpc hcf hrest _ _ ih hctx hw hl hd
      subst Γ₀; subst w
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      exact ih rfl hw hl (hd.2 hd')
  case resBorrowRight =>
      intro Γ₀ Α v w α β p f ht hrest _ ih hctx hw hl hd
      subst Γ₀; subst w
      exact ih rfl hw hl hd
  case mutBorrow =>
      intro Γ₀ Α₀ source target α β τ_p τ'_p τ_c τ'_c
        hsource htarget hle hpromise hcurrent _
        ihPromise ihCurrent hctx hw hl hd
      subst Γ₀; subst source; subst target
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      intro hdead
      exact (extSubtype_empty_alpha hcurrent.toExtSubtype (filterLe_dead_of_dead hdead)).trans_ext
        ((hd (BC.LftDead.leDead hdead hle)).trans_ext hpromise.toExtSubtype)
  case mutLoan | shrLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih hctx hw hl hd
      subst Γ₀; subst source; subst target
      exact ih rfl (by simpa only [BC.Value.WellFormedL] using hw) (by lcv_close) hd
  case shrLoanSubsumed =>
      intro Γ₀ Α₀ v₀ v₁ α β τ τ' hsource htarget hmem hle hinner ih hctx hw hl hd
      subst Γ₀; subst v₀; subst v₁
      exact ih rfl (by simpa only [BC.Value.WellFormedL] using hw) (by lcv_close) hd
  case mutLoanDeadLeft | shrLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih hctx hw hl hd
      subst Γ₀; subst source; subst target
      exact ih rfl (by simpa only [BC.Value.WellFormedL] using hw) (by lcv_close) hd
  case mutLoanSame | shrLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih hctx hw hl hd
      subst Γ₀; subst source; subst target
      exact ih rfl hw hl hd
  case bot =>
      intro Γ₀ Α₀ source target τ τ_b hsource htarget hforget hcompat _ hctx hw hl hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable ⟨rfl, rfl⟩ rfl hforget
  case mutLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner hforget ihInner hctx hw hl hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable ⟨rfl, rfl⟩ rfl hforget
  case covariant | contravariant | invariant => intros; trivial

private theorem BCValueEndableSource.deadBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hsource : BCValueEndableSource D Δ Γ Alpha τ)
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC) (hτl : τ.Closed) :
    BCValueDeadBorrow D Δ Γ Alpha τ := by
  obtain ⟨Α, target, hs, hend⟩ := hsource
  have hTF := BC.ExtSubtype.toExtTransFreeRec hD hw hs
  refine BCValueDeadBorrow_of_subtypeTF hD hw.toL hτl hTF ?_
  rcases hend with ⟨he, hl⟩ | ⟨inside, hf⟩
  · exact endable_live_deadBorrow hD ((hs.wellFormedL_iff hD hτl).mp hw.toL)
      ((hs.closed_iff hD).mp hτl) he hl
  · exact BCValueDeadBorrow_of_forgettable ⟨rfl, rfl⟩ rfl hf

private theorem BCValueEndableSource_pending_mutBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (hD : D.WellFormed)
    (hw : (BC.Value.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC)
    (hl : (BC.Value.mutBorrow α τ_p τ_c).Closed)
    (hpending : BC.LftDead (Γ.killSet Alpha) α)
    (hsource :
      BCValueEndableSource D Δ Γ Alpha
        (.mutBorrow α τ_p τ_c)) :
    BC.ExtSubtype D Δ.toBC (.ext (Γ.killSet Alpha)) ∅ .regular τ_c τ_p := by
  exact hsource.deadBorrow hD hw hl (by rwa [BC.LftVar.toFree?_monadLift])

end BorrowCheck.LLBCA

end

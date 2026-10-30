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

private def BCValueEndableSource
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (τ : BC.Value) : Prop :=
  (∃ (Α : BC.LftSet) (τ' : BC.Value),
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α τ τ' ∧
    τ'.Endable D Δ.toBC (Γ.killSet Alpha) ∧
    τ'.AllValidLifetimes Γ) ∨
  ∃ (Α : BC.LftSet) (inside : Bool),
    BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ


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
  Or.inl ⟨∅, τ, .refl rfl, hend, hlive⟩

private theorem BCValueEndableSource_of_forgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) :
    BCValueEndableSource D Δ Γ Alpha τ :=
  Or.inr ⟨Α, inside, h⟩

private theorem BCValueEndableSource_mono (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Α₁ : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (hwf₀ : BC.Value.WellFormedL D Δ.toBC τ₀)
    (hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α₁ τ₀ τ₁)
    (hsource : BCValueEndableSource D Δ Γ Alpha τ₁)
    (hl₀ : τ₀.Closed := by lcv_close) :
    BCValueEndableSource D Δ Γ Alpha τ₀ := by
  rcases hsource with
    ⟨Α₂, τ₂, h₁₂, hend, hlive⟩ |
    ⟨Α, inside, hforget⟩
  · exact Or.inl
      ⟨Α₁ ∪ Α₂, τ₂,
        BC.Subtype.trans (hsub.mono_alpha Finset.subset_union_left)
          (h₁₂.mono_alpha Finset.subset_union_right), hend, hlive⟩
  · exact Or.inr
      ⟨Α₁ ∪ Α, inside,
        BC.Subtype.forgettable_leftRecCS hD hwf₀ hl₀ (hsub.mono_alpha Finset.subset_union_left)
          (hforget.mono_alpha Finset.subset_union_right)⟩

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

private theorem BCValueChildSources_of_forgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwfτ : BC.Value.WellFormedL D Δ.toBC τ)
    (hforget :
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ) :
    BCValueChildSources D Δ Γ Alpha τ := by
  cases hforget with
  | symbolic hv => subst hv; trivial
  | fnPtr hv => subst hv; trivial
  | ifThenElse hv h₀ h₁ =>
      subst hv
      exact ⟨BCValueEndableSource_of_forgettable h₀,
        BCValueEndableSource_of_forgettable h₁⟩
  | resLoan hv hc hf =>
      subst_vars
      cases hc with
      | mutBorrow hv hs hfc =>
          injection hv with hα hp hc'
          rw [BC.LftVar.monadLift_inj] at hα
          subst hα hp hc'
          refine ⟨BCValueEndableSource_of_forgettable hfc, ?_⟩
          intro hd
          cases hf with
          | mutLoan hv hff hi =>
              injection hv with hβ hf'
              subst hf'
              exact BCValueEndableSource_of_forgettable hff
          | var hv | box hv | tuple hv | lit hv | mutBorrow hv | shrBorrow hv | shrLoan hv
          | resLoan hv | resBorrow hv | adt hv | cons hv | struct hv | bot hv
          | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv
      | resLoan hv | resBorrow hv | adt hv | cons hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resBorrow hv hf =>
      subst_vars
      cases hf with
      | mutBorrow hv hs hfc =>
          injection hv with hβ hp hc'
          subst hc'
          exact BCValueEndableSource_of_forgettable hfc
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv
      | resLoan hv | resBorrow hv | adt hv | cons hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | var htarget hconstraint =>
      subst_vars
      trivial
  | box htarget hinner =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | tuple htarget hcomponents =>
      subst_vars
      intro i hi
      exact BCValueEndableSource_of_forgettable
        (hcomponents i hi)
  | lit htarget =>
      subst_vars
      trivial
  | mutBorrow htarget hsub hinner =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | shrBorrow htarget =>
      subst_vars
      trivial
  | mutLoan htarget hinner hallow =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | shrLoan htarget hinner hallow =>
      subst_vars
      exact BCValueEndableSource_of_forgettable hinner
  | bot htarget =>
      subst_vars
      trivial
  | adt htarget hdB hlenα hlenτ hlft hvars =>
      subst_vars
      obtain ⟨⟨_, _, _⟩, hargs⟩ := BC.Value.WellFormedL.adt_iff.mp hwfτ
      intro hlc T_d hd n γs _ k hk
      obtain rfl := hdB.unique hd
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      exact BCValueEndableSource_of_forgettable
        (BC.TypeDecl.fieldTypes_forgettable_exists hD hd hlenτ.symm hargs
          (BC.Values.LC_iff.mp hlc.2) hlft hvars n (List.getElem_mem hk))
  | struct htarget hdB _ _ hone hex0 hτf hfields =>
      subst_vars
      rename_i T₀ Td₀ αs₀ τs₀ _ _
      rintro - T_d hd n γs - k hk
      obtain rfl := hdB.unique hd
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      match n with
      | 0 =>
          have hγ : Td₀.fieldTypes 0 αs₀ τs₀ γs = Td₀.fieldTypes 0 αs₀ τs₀ [] := by
            rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0,
              BC.TypeDecl.fieldTypes_of_ctorExists_nil hex0]
          have hk' : k < (Td₀.fieldTypes 0 αs₀ τs₀ []).length := hγ ▸ hk
          rw [List.getElem_of_eq hγ hk]
          exact BCValueEndableSource_of_forgettable (hfields k hk')
      | m + 1 =>
          rw [fieldTypes_eq_nil (by omega)] at hk
          simp at hk
  | cons htarget _ _ _ _ hfields =>
      subst_vars
      intro k hk
      exact BCValueEndableSource_of_forgettable (hfields k hk)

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
      exact Or.inl ⟨∅, _, .refl rfl, h i hi, hlive _ (List.getElem_mem hi)⟩
  | mutBorrow hv _ hc =>
      subst hv
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hlive
      /- The recursion into the current type is unconditional, so the
         `endable-source` disjunct is available whether or not the borrow is
         pending. -/
      exact Or.inl ⟨∅, _, .refl rfl, hc, hlive.2.2⟩
  | mutLoan hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_mutLoan] at hlive
      exact Or.inl ⟨∅, _, .refl rfl, h, hlive.2⟩
  | shrLoan hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_shrLoan] at hlive
      exact Or.inl ⟨∅, _, .refl rfl, h, hlive.2⟩
  | box hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_box] at hlive
      exact Or.inl ⟨∅, _, .refl rfl, h, hlive⟩
  | cons hv h =>
      subst hv
      rw [BC.Value.AllValidLifetimes_cons] at hlive
      intro k hk
      exact Or.inl ⟨∅, _, .refl rfl, h k hk, hlive _ (List.getElem_mem hk)⟩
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
        exact Or.inl ⟨∅, τ', heq.1, he, hl⟩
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
        exact Or.inl ⟨∅, τ', heq.1, he, hl⟩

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

/-- Inversion of BC's `Forgettable-MutableLoan`. -/
private theorem BC.Forgettable.mutLoan_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧ (inside = true ∨ BC.LftDead Γ (BC.LftVar.toFree? β)) := by
  cases h with
  | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | mutLoan htarget hinner hallow =>
      injection htarget with hβ hτ
      subst hβ hτ
      rw [BC.LftVar.toFree?_monadLift]
      exact ⟨hinner, hallow⟩
  | var htarget _ => simp at htarget
  | box htarget _ => simp at htarget
  | tuple htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | mutBorrow htarget _ _ => simp at htarget
  | shrBorrow htarget => simp at htarget
  | shrLoan htarget _ _ => simp at htarget
  | adt htarget _ _ _ _ _ => simp at htarget
  | cons htarget _ _ _ _ _ => simp at htarget
  | struct htarget _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

/-- Inversion of BC's `Forgettable-SharedLoan`. -/
private theorem BC.Forgettable.shrLoan_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.shrLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ ∧
      (inside = true ∨ BC.LftDead Γ (BC.LftVar.toFree? β) ∨
        ∃ γ ∈ Α, BC.LftLe Γ (BC.LftVar.toFree? β) γ) := by
  cases h with
  | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | shrLoan htarget hinner hallow =>
      injection htarget with hβ hτ
      subst hβ hτ
      rw [BC.LftVar.toFree?_monadLift]
      exact ⟨hinner.change_alpha_insert hallow (Finset.Subset.refl _), hallow⟩
  | var htarget _ => simp at htarget
  | box htarget _ => simp at htarget
  | tuple htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | mutBorrow htarget _ _ => simp at htarget
  | shrBorrow htarget => simp at htarget
  | mutLoan htarget _ _ => simp at htarget
  | adt htarget _ _ _ _ _ => simp at htarget
  | cons htarget _ _ _ _ _ => simp at htarget
  | struct htarget _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

/-- Inversion of BC's `Forgettable-MutableBorrow`. -/
private theorem BC.Forgettable.mutBorrow_inv' {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {β : Option BC.LftVar} {τ_p τ_c : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutBorrow β τ_p τ_c)) :
    BC.Subtype D Δ (Γ.kill (BC.LftVar.toFree? β)) ∅ τ_c τ_p ∧
      BC.Forgettable D Δ Γ ∅ true τ_c := by
  cases h with
  | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | mutBorrow htarget hsub hinner =>
      injection htarget with hβ hp hc
      subst hβ hp hc
      rw [BC.LftVar.toFree?_monadLift]
      exact ⟨hsub, hinner.change_alpha_inside⟩
  | var htarget _ => simp at htarget
  | box htarget _ => simp at htarget
  | tuple htarget _ => simp at htarget
  | lit htarget => simp at htarget
  | shrBorrow htarget => simp at htarget
  | mutLoan htarget _ _ => simp at htarget
  | shrLoan htarget _ _ => simp at htarget
  | adt htarget _ _ _ _ _ => simp at htarget
  | cons htarget _ _ _ _ _ => simp at htarget
  | struct htarget _ _ _ _ _ => simp at htarget
  | bot htarget => simp at htarget

/-- A forgettable type is deeply sourced: `Forgettable-MutableLoan` and
    `-SharedLoan` carry forgettability of the payload. -/
private theorem BCValueDeepSources_of_forgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed) :
    ∀ {τ : BC.Value} {Α : BC.LftSet} {inside : Bool},
      BC.Value.WellFormedL D Δ.toBC τ →
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ →
      BCValueDeepSources D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro Α inside hwf hf
      have hwf_f : BC.Value.WellFormedL D Δ.toBC f := by
        simp only [BC.Value.WellFormedL] at hwf
        exact hwf.2.2.2.2
      refine ⟨BCValueChildSources_of_forgettable hD hwf hf, ?_⟩
      intro hd
      cases hf with
      | resLoan hv hb hl =>
          cases hv
          exact ihf hwf_f (BC.Forgettable.mutLoan_inv' hl).1
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv | mutBorrow hv
      | resBorrow hv | adt hv | cons hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resBorrow α p β f ihp ihf =>
      intro Α inside hwf hf
      exact BCValueChildSources_of_forgettable hD hwf hf
  | mutLoan α τ ih =>
      intro Α inside hwf hforget
      rw [BC.Value.WellFormedL.mutLoan_iff] at hwf
      obtain ⟨hinner, -⟩ := BC.Forgettable.mutLoan_inv' hforget
      exact ⟨BCValueChildSources_of_forgettable hD
        (by simpa only [BC.Value.WellFormedL.mutLoan_iff] using hwf) hforget,
        ih hwf hinner⟩
  | shrLoan α τ ih =>
      intro Α inside hwf hforget
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwf
      obtain ⟨hinner, -⟩ := BC.Forgettable.shrLoan_inv' hforget
      exact ⟨BCValueChildSources_of_forgettable hD
        (by simpa only [BC.Value.WellFormedL.shrLoan_iff] using hwf) hforget,
        ih hwf hinner⟩
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _
  | var _ | tuple _ _ | mutBorrow _ _ _ _ _ | shrBorrow _ _ _
  | box _ _ | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro Α inside hwf hforget
      exact BCValueChildSources_of_forgettable hD hwf hforget


set_option maxHeartbeats 1000000 in
/-- **Deep sourcing is preserved by going down a trans-free subtyping.**

    The conclusion is deep as well as the hypothesis; that is what lets
    `Subtype-MutableLoan-Same` and `-SharedLoan-Right` hand the unwrapped
    target to the induction hypothesis. The induction is over the trans-free
    normal form so that every intermediate target is a component of the
    original one and inherits its lifetime validity: a folded ADT target's
    lifetime arguments are then closed, as its `BCValueChildSources` clause
    requires. -/
private theorem BCValueDeepSources_of_subtypeTF {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} (hD : D.WellFormed)
    {source target : BC.Value}
    {Α₁ : BC.LftSet}
    (hsub : BC.SubtypeTF D Δ.toBC (Γ.killSet Alpha) Α₁ source target) :
    target.AllValidLifetimes Γ →
    BCValueEndableSource D Δ Γ Alpha target →
    BCValueDeepSources D Δ Γ Alpha target →
    BC.Value.WellFormedL D Δ.toBC source → source.ClosedIn [] →
    BCValueDeepSources D Δ Γ Alpha source := by
  refine BC.SubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.killSet Alpha →
      target.AllValidLifetimes Γ →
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
      intro Γ₀ Α₀ v₀ τ he hctx hval hes hds hwf hlS
      subst he
      exact hds
  case literalValue | symbolicElim | symbolicSubtype | symbolicLeft | shrBorrow | fnPtr =>
      intros
      subst_vars
      trivial
  case ifThenElse =>
      intro Γ₀ Α v w τ₀ τ₁ τ'₀ τ'₁ s hv hw h₀ h₁ ih₀ ih₁ hctx hval hes hds hwf hlS
      subst Γ₀; subst v; subst w
      have hwf := BC.Value.WellFormedL.ifThenElse_iff.mp hwf
      exact ⟨BCValueEndableSource_mono hD hwf.2.1 h₀.toSubtype hds.1,
        BCValueEndableSource_mono hD hwf.2.2 h₁.toSubtype hds.2⟩
  case resLoan =>
      intro Γ₀ Α v w α α' β β' p p' c c' f f' hs ht ha hb hp hc hf _ ihp ihc ihf
        hctx hval hes hds hw hlS
      subst Γ₀; subst v; subst w
      simp only [BC.Value.WellFormedL] at hw
      refine ⟨⟨BCValueEndableSource_mono hD hw.2.2.2.1 hc.toSubtype hds.1.1, ?_⟩, ?_⟩
      · intro hd
        rw [BC.LftVar.toFree?_monadLift] at hd
        have hd' : BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? (BC.LftVar.ofOpt α')) := by
          rw [BC.LftVar.toFree?_ofOpt]
          exact .leDead hd ha
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hd'
        exact BCValueEndableSource_mono hD hw.2.2.2.2 hf.toSubtype (hds.1.2 hd')
      · intro hd
        rw [BC.LftVar.toFree?_monadLift] at hd
        have hd' : BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? (BC.LftVar.ofOpt α')) := by
          rw [BC.LftVar.toFree?_ofOpt]
          exact .leDead hd ha
        rw [← BC.LftVar.monadLift_eq_ofOpt] at hd'
        exact ihf rfl (BC.Value.AllValidLifetimes_resLoan.mp hval).2.2.2.2 (hds.1.2 hd')
          (hds.2 hd') hw.2.2.2.2 (by lcv_close)
  case resBorrow =>
      intro Γ₀ Α v w α α' β β' p p' f f' hs ht ha hb hp hf _ ihp ihf hctx hval hes hds hw hlS
      subst Γ₀; subst v; subst w
      simp only [BC.Value.WellFormedL] at hw
      exact BCValueEndableSource_mono hD hw.2.1
        hp.toSubtype hds
  case resLoanLeft =>
      intro Γ₀ Α v w α β p c f e hs hpc hcf hce hcompat hguard hrest _ ih
        hctx hval hes hds hw hlS
      subst Γ₀; subst v
      simp only [BC.Value.WellFormedL] at hw
      have hdl := ih rfl hval hes hds
        (BC.Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) (by lcv_close)
      have hcur := (BC.Forgettable.mutBorrow_inv' hguard).2
      exact ⟨⟨BCValueEndableSource_mono hD hw.2.2.2.1
 hce
        (BCValueEndableSource_of_forgettable hcur), fun _ => hdl.1⟩, fun _ => hdl.2⟩
  case resBorrowLeft =>
      intro Γ₀ Α v w α β p f hs hd hrest ih hctx hval hes hds hw hlS
      subst Γ₀; subst v
      exact ih rfl hval hes hds
        (((BC.SubtypeM.resBorrowActivate (Α := ∅) (m := .regular) rfl rfl (by decide)
            hd).wellFormedL_iff hD).mp hw)
        (by lcv_close)
  case resLoanRight =>
      intro Γ₀ Α v w α β p c f ht hd hpc hcf hrest hwpR hwcR ih hctx hval hes hds hw hlS
      subst Γ₀; subst w
      have hwfM := (hrest.toSubtype.wellFormedL_iff hD).mp hw
      have hval_u := BC.Value.AllValidLifetimes_resLoan.mp hval
      exact ih rfl (BC.Value.AllValidLifetimes_mutLoan.mpr ⟨hval_u.2.1, hval_u.2.2.2.2⟩)
        (BCValueEndableSource_mono hD hwfM
          (BC.SubtypeTF.resLoanRight (Α := ∅) rfl hd hpc hcf (.refl rfl) hwpR hwcR).toSubtype hes)
        ⟨hds.1.2 (by rwa [BC.LftVar.toFree?_monadLift]),
          hds.2 (by rwa [BC.LftVar.toFree?_monadLift])⟩ hw hlS
  case resBorrowRight =>
      intro Γ₀ Α v w α β p f ht hrest _ ih hctx hval hes hds hw hlS
      subst Γ₀; subst w
      have hwfM := (hrest.toSubtype.wellFormedL_iff hD).mp hw
      have hval_u := BC.Value.AllValidLifetimes_resBorrow.mp hval
      exact ih rfl (BC.Value.AllValidLifetimes_mutBorrow.mpr ⟨hval_u.2.1, hval_u.2.2.2, hval_u.2.2.1⟩)
        (BCValueEndableSource_mono hD hwfM
          (BC.SubtypeM.resBorrowRight (Α := ∅) rfl rfl) hes)
        hds hw hlS
  case mutBorrow =>
      intro Γ₀ Α₀ source target α β τ_p τ'_p τ_c τ'_c
        hsource htarget hle hpromise hcurrent _
        ihPromise ihCurrent hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.mutBorrow_iff] at hwfS
      exact BCValueEndableSource_mono hD hwfS.2.2
        hcurrent.toSubtype hcs
  case mutLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Value.AllValidLifetimes_mutLoan.mp hval
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS
          hinner.toSubtype hcs,
        ih rfl hval_u.2 hcs hdeep hwfS (by lcv_close)
⟩
  case shrLoan =>
      intro Γ₀ Α₀ source target α β τ τ' hsource htarget hle hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Value.AllValidLifetimes_shrLoan.mp hval
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS
          hinner.toSubtype hcs,
        ih rfl hval_u.2 hcs hdeep hwfS (by lcv_close)
⟩
  case shrLoanSubsumed =>
      intro Γ₀ Α₀ v₀ v₁ α β τ τ' hsource htarget hmem hle hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst v₀; subst v₁
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS
          hinner.toSubtype hes,
        ih rfl hval hes hds hwfS (by lcv_close)
⟩
  case box =>
      intro Γ₀ Α₀ source target τ τ' hsource htarget hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.box_iff] at hwfS
      exact BCValueEndableSource_mono hD hwfS
        hinner.toSubtype hcs
  case tuple =>
      intro Γ₀ Α₀ source target τs τs' hsource htarget hlen hcomponents ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.tuple_iff] at hwfS
      intro i hi
      exact BCValueEndableSource_mono hD (hwfS _ (List.getElem_mem hi))
        (hcomponents i hi).toSubtype (hcs i (by omega))
  case bot =>
      intro Γ₀ Α₀ source target τ τ_b hsource htarget hforget hcompat _
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source
      exact BCValueDeepSources_of_forgettable hD hwfS hforget
  case mutLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner hforget
        ihInner hctx hval hes hds hwfS hlS
      subst Γ₀; subst source
      exact BCValueDeepSources_of_forgettable hD hwfS hforget
  case mutLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      rw [BC.Value.WellFormedL.mutLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS
          hinner.toSubtype hes,
        ih rfl hval hes hds hwfS (by lcv_close)
⟩
  case shrLoanDeadLeft =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hdead hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      rw [BC.Value.WellFormedL.shrLoan_iff] at hwfS
      exact ⟨BCValueEndableSource_mono hD hwfS
          hinner.toSubtype hes,
        ih rfl hval hes hds hwfS (by lcv_close)
⟩
  case mutLoanSame =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Value.AllValidLifetimes_mutLoan.mp hval
      simp only [BCValueChildSources] at hcs
      exact ih rfl hval_u.2 hcs hdeep hwfS (by lcv_close)

  case shrLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner ih
        hctx hval hes hds hwfS hlS
      subst Γ₀; subst source; subst target
      obtain ⟨hcs, hdeep⟩ := hds
      have hval_u := BC.Value.AllValidLifetimes_shrLoan.mp hval
      simp only [BCValueChildSources] at hcs
      exact ih rfl hval_u.2 hcs hdeep hwfS (by lcv_close)

  case adt =>
      intro Γ₀ Α₀ source target T T_d αs αs' τs τs' hsource htarget hdB hlenα
        hlft hlenτ hargsTF hcall hwTa hwSa ihArgs hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      have hargs : ∀ j (hj : j < τs.length),
          BC.SubtypeV D Δ.toBC (Γ.killSet Alpha) (T_d.tyVarVariance j) τs[j]
            (τs'[j]'(hlenτ ▸ hj)) :=
        fun j hj => (hargsTF j hj).toSubtypeV
      have hview : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α₀
          (.adt T (αs.map BC.LftVar.ofOpt) τs) (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
        (BC.SubtypeTF.adt rfl rfl hdB hlenα hlft hlenτ hargsTF hcall hwTa hwSa).toSubtype
      have hwfTarget : BC.Value.WellFormedL D Δ.toBC (.adt T (αs'.map BC.LftVar.ofOpt) τs') :=
        (hview.wellFormedL_iff hD).mp hwfS
      obtain ⟨⟨T_dw, hdw, _, hlenτd⟩, hargsWf⟩ :=
        BC.Value.WellFormedL.adt_iff.mp hwfS
      obtain rfl := hdB.unique hdw
      obtain ⟨⟨T_dw', hdw', hlenαd', hlenτd'⟩, hargsWf'⟩ :=
        BC.Value.WellFormedL.adt_iff.mp hwfTarget
      obtain rfl := hdB.unique hdw'
      have hcS : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed := hlS
      have hcT : (BC.Value.adt T (αs'.map BC.LftVar.ofOpt) τs').Closed :=
        ((hview.toCompatRec hD hwfS).closed_iff hD).mp hcS
      have hcl : (∀ v ∈ τs, v.Closed) ∧ ∀ v ∈ τs', v.Closed := by
        exact ⟨fun v hv => (BC.Values.LC_iff.mp hcS.2) v hv,
          fun v hv => (BC.Values.LC_iff.mp hcT.2) v hv⟩
      have hok : BC.SubstWfOk D T_d Δ.toBC τs τs' :=
        ⟨hD, hlenτd, hlenτd', hargsWf, hargsWf',
          List.ext_getElem (by simpa using hlenτ) (fun j h₀ h₁ => by
            simp only [List.length_map] at h₀ h₁
            simp only [List.getElem_map]
            exact (hargs j h₀).toShape), hcl.1, hcl.2⟩
      have hsrcW := hwfS.toWF hlS
      have hargsF : (∀ v ∈ τs, v.WellFormed D Δ.toBC) ∧ ∀ v ∈ τs', v.WellFormed D Δ.toBC :=
        ⟨(BC.Value.WellFormed.adt_iff.mp hsrcW).2.1,
          (BC.Value.WellFormed.adt_iff.mp (hview.wf_fwd hD hsrcW)).2.1⟩
      rintro - T_dg hdg n γs hγ k hk
      obtain rfl := hdg.unique hdB
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id'] at hk ⊢
      have hk' : k < (T_dg.fieldTypes n αs' τs' γs).length := by
        simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
      have hargsM : ∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC (Γ.killSet Alpha)
          (T_dg.adtMode j .regular) (T_dg.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj)) := by
        intro j hj
        unfold BC.TypeDecl.adtMode
        split
        · exact hcall j hj ‹_›
        · exact hargs j hj
      exact BCValueEndableSource_mono hD
        (hl₀ := BC.TypeDecl.fieldTypes_getElem_closed hD hdg hlS.2 k hk)
        (BC.TypeDecl.fieldTypes_wellFormedL hD hdg hwfS k hk)
        (BC.TypeDecl.fieldTypes_subtype_exists (Α := ∅)
          (hD.consistent hdg) (hD.wfVarianceCond hdg)
          (hD.wellFormedCtors hdg) (hD.wfCallable hdg) γs hok hlenα hlft hlenτ hargsM
          hargsF.1 hargsF.2 k hk)
        (hcs hcT T_dg hdg n γs hγ k hk')
  case cons =>
      intro Γ₀ Α₀ source target T n τs τs' υs υs' hsource htarget
        hlenτ hcompat hlen hcomponents _ ihComponents hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources] at hcs
      rw [BC.Value.WellFormedL.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono hD (hwfS.2.2 _ (List.getElem_mem hk))
        (hcomponents k hk).toSubtype (hcs k (by omega))
  case consAdt =>
      intro Γ₀ Α₀ source target T T_d n αs' τs τs' υs τf hsource htarget
        hdB hlenα hlenτ hcompat hwT hn hex hτf hlenυ hcomponents ihComponents
        hctx hval hes hds hwfS hlS
      subst_vars
      have hcs := hds.childSources
      simp only [BCValueChildSources, List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt,
        List.map_id'] at hcs
      rw [BC.Value.WellFormedL.cons_iff] at hwfS
      intro k hk
      exact BCValueEndableSource_mono hD (hwfS.2.2 _ (List.getElem_mem hk))
        (hcomponents k hk).toSubtype
        (hcs (adt_closed_of_compat hD hlenτ hcompat hlS.1) T_d hdB n [] (.inl hex) k (by omega))
  case adtStruct =>
      intro Γ₀ Α₀ source target T T_d αs τs τs' υs τf hsource htarget hdB
        hlenα hone hex0 hlenτ hcompat hτf hlenυ hcomponents _ _ ihComponents
        hctx hval hes hds hwfS hlS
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
        exact BCValueEndableSource_mono hD
          (hl₀ := BC.TypeDecl.fieldTypes_getElem_closed hD hdB hlS.2 k hk₀)
          (BC.TypeDecl.fieldTypes_wellFormedL hD hdB hwfS k hk₀)
          (hcomponents k hk₀).toSubtype (hcs k hkυ)
      · rw [fieldTypes_eq_nil (by omega)] at hk
        exact absurd hk (by simp)
  case adtStructAdt =>
      intro Γ₀ Α₀ source target T T_d αs αs' τs τs' hsource htarget hdB hone hex0
        hlenα hlenα' hlenτ hcompat hwT hfields _ ihFields hctx hval hes hds hwfS hlS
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
        exact BCValueEndableSource_mono hD
          (hl₀ := BC.TypeDecl.fieldTypes_getElem_closed hD hdB hlS.2 k hk₀)
          (BC.TypeDecl.fieldTypes_wellFormedL hD hdB hwfS k hk₀)
          (hfields k hk₀).toSubtype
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
  rcases hsource with ⟨Α₂, target, hsub, hend, hlive⟩ | ⟨Α, inside, hforget⟩
  · have hwfTarget : BC.Value.WellFormedL D Δ.toBC target :=
      (BC.Subtype.wellFormedL_iff hD hsub).mp hwfτ
    exact (BCValueDeepSources_of_subtypeTF hD
      (BC.Subtype.toTransFreeRec hD (hwfτ.toWF hτl) hτl ((hsub.closed_iff hD).mp hτl) hsub) hlive
      (BCValueEndableSource_of_endable hend hlive)
      (endable_live_deepSources hD hwfTarget hend hlive) hwfτ hτl).childSources
  · exact BCValueChildSources_of_forgettable hD hwfτ hforget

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

private def BCValueDeadBorrow
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime) :
    BC.Value → Prop
  | .mutBorrow α τ_p τ_c =>
      BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) →
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ τ_c τ_p
  | .mutLoan _ τ => BCValueDeadBorrow D Δ Γ Alpha τ
  | .shrLoan _ τ => BCValueDeadBorrow D Δ Γ Alpha τ
  | .resLoan α p c _ f =>
      (BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) →
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ c p ∧
          BC.Forgettable D Δ.toBC (Γ.killSet Alpha) ∅ true c) ∧
        (BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? α) → BCValueDeadBorrow D Δ Γ Alpha f)
  | .resBorrow _ p β f =>
      BC.LftDead (Γ.killSet Alpha) (BC.LftVar.toFree? β) →
        BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ p f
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
      refine ⟨fun hd => BC.Value.Endable.resLoan_deadRec hD hw hcl hend ?_,
        fun _ => ihf (BC.Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2 (by lcv_close)
          hendf hlive_u.2.2.2.2⟩
      rwa [BC.LftVar.toFree?_ofOpt] at hd
  | resBorrow α p β f ihp ihf =>
      intro hw _ hend hlive hd
      have hlive_u := BC.Value.AllValidLifetimes_resBorrow.mp hlive
      obtain ⟨a, rfl, -⟩ := hlive_u.1
      obtain ⟨b, rfl, -⟩ := hlive_u.2.1
      rw [BC.LftVar.toFree?_ofOpt] at hd
      exact (BC.Value.Endable_resBorrow.mp hend).2 hd
  | mutBorrow α τ_p τ_c _ _ =>
      intro hw _ hend hlive hdead
      obtain ⟨a, rfl, -⟩ := (BC.Value.AllValidLifetimes_mutBorrow.mp hlive).1
      rw [BC.LftVar.toFree?_ofOpt] at hdead
      exact (BC.Value.Endable_mutBorrow.mp hend).1 hdead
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

/-- A forgettable type is dead-borrow sound: `Forgettable-MutableBorrow` states
    its subtyping premise at `Γ'.kill α`, which a dead `α` collapses to `Γ'`. -/
private theorem BCValueDeadBorrow_of_forgettable {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ : BC.Value} {Α : BC.LftSet} {inside : Bool},
      BC.Forgettable D Δ.toBC (Γ.killSet Alpha) Α inside τ →
      BCValueDeadBorrow D Δ Γ Alpha τ := by
  intro τ
  induction τ using BC.Value.induct with
  | resLoan α p c β f ihp ihc ihf =>
      intro Α inside hf
      cases hf with
      | resLoan hv hb hl =>
          injection hv with hα hp hc hβ hf'
          subst hα hp hc hβ hf'
          obtain ⟨hsub, hfc⟩ := BC.Forgettable.mutBorrow_inv' hb
          rw [BC.LftVar.toFree?_monadLift] at hsub
          simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift]
          refine ⟨?_, ?_⟩
          · intro hd
            exact ⟨by simpa only [BC.LftCtx.kill_eq_of_dead hd] using hsub, hfc⟩
          · intro hd
            exact ihf (BC.Forgettable.mutLoan_inv' hl).1
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv | mutBorrow hv
      | resBorrow hv | adt hv | cons hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | resBorrow α p β f ihp ihf =>
      intro Α inside hf
      cases hf with
      | resBorrow hv hb =>
          injection hv with hα hp hβ hf'
          subst hα hp hβ hf'
          obtain ⟨hs, hc⟩ := BC.Forgettable.mutBorrow_inv' hb
          rw [BC.LftVar.toFree?_monadLift] at hs
          intro hd
          rw [BC.LftVar.toFree?_monadLift] at hd
          simpa only [BC.LftCtx.kill_eq_of_dead hd] using hs
      | var hv | box hv | tuple hv | lit hv | mutLoan hv | shrBorrow hv | shrLoan hv | mutBorrow hv
      | resLoan hv | adt hv | cons hv | struct hv | bot hv
      | symbolic hv | ifThenElse hv | fnPtr hv => cases hv
  | mutBorrow α τ_p τ_c _ _ =>
      intro Α inside hforget hdead
      obtain ⟨hsub, _⟩ := BC.Forgettable.mutBorrow_inv' hforget
      rwa [killDead_eq_self hdead] at hsub
  | mutLoan α τ ih =>
      intro Α inside hforget
      exact ih (BC.Forgettable.mutLoan_inv' hforget).1
  | shrLoan α τ ih =>
      intro Α inside hforget
      exact ih (BC.Forgettable.shrLoan_inv' hforget).1
  | lit _ | symbolic _ _ | ifThenElse _ _ _ _ _ | var _ | tuple _ _ | shrBorrow _ _ _ | box _ _
  | adt _ _ _ _ | cons _ _ _ _ _ _ | bot _ _ | fnPtr _ =>
      intro _ _ _
      trivial

set_option maxHeartbeats 1000000 in
/-- **Dead-borrow soundness is preserved by going down a subtyping.** The
    induction runs on the trans-free normal form, whose every source is a
    component of the original source and is therefore closed outside its
    layout annotations, as the forgettability transport of a dead reserved
    loan's current needs. -/
private theorem BCValueDeadBorrow_of_subtypeTF {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {source target : BC.Value}
    {Α₁ : BC.LftSet}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormedL D Δ.toBC) (hsourceL : source.Closed)
    (hsub : BC.SubtypeTF D Δ.toBC (Γ.killSet Alpha) Α₁ source target) :
    BCValueDeadBorrow D Δ Γ Alpha target →
    BCValueDeadBorrow D Δ Γ Alpha source := by
  refine BC.SubtypeTF.rec
    (motive_1 := fun ctx _Α₀ source target _ =>
      ctx = Γ.killSet Alpha →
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
        have hc0 := hc.toSubtype.to_empty_alpha
          (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
        exact ⟨.transRule hc0 (.transRule htarget.1 hp.toSubtype),
          BC.Subtype.forgettable_leftRecCS hD hw.2.2.2.1 (by lcv_close) hc0 htarget.2⟩
      · intro hdead
        exact ihf rfl hw.2.2.2.2 (by lcv_close) (hd.2 (.leDead hdead ha))
  case resBorrow =>
      intro Γ₀ Α v w α α' β β' p p' f f' hs ht ha hb hp hf _ ihp ihf hctx hw hl hd
      subst Γ₀; subst v; subst w
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      intro hdead
      exact .transRule
        (hp.toSubtype.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h))
        (.transRule (hd (hdead.leDead hb)) hf.toSubtype)
  case resLoanLeft =>
      intro Γ₀ Α v w α β p c f e hs hpc hcf hce hcompat hguard hrest _ ih
        hctx hw hl hd
      subst Γ₀; subst v
      simp only [BCValueDeadBorrow, BC.LftVar.toFree?_monadLift] at hd ⊢
      rw [BC.Value.WellFormedL.resLoan_iff] at hw
      have hdl := ih rfl (BC.Value.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2) (by lcv_close) hd
      obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hguard
      refine ⟨fun hdead => ?_, fun _ => hdl⟩
      have hce0 := hce.to_empty_alpha (fun _ h => BC.LftSet.dead_of_mem_filterLe hdead h)
      exact ⟨.transRule hce0 (by simpa only [BC.LftVar.toFree?,
          BC.LftCtx.kill_eq_of_dead BC.LftDead.empty] using hep),
        BC.Subtype.forgettable_leftRecCS hD hw.2.2.2.1 (by lcv_close) hce0 hfe⟩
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
      exact BC.Subtype.trans (hcurrent.toSubtype.to_empty_alpha (filterLe_dead_of_dead hdead))
        (BC.Subtype.trans (hd (BC.LftDead.leDead hdead hle)) hpromise.toSubtype)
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
      exact BCValueDeadBorrow_of_forgettable hforget
  case mutLoanRight =>
      intro Γ₀ Α₀ source target α τ τ' hsource htarget hinner hforget ihInner hctx hw hl hd
      subst Γ₀; subst source
      exact BCValueDeadBorrow_of_forgettable hforget
  case covariant | contravariant | invariant => intros; trivial

private theorem BCValueEndableSource.deadBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {τ : BC.Value}
    (hsource : BCValueEndableSource D Δ Γ Alpha τ)
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC) (hτl : τ.Closed) :
    BCValueDeadBorrow D Δ Γ Alpha τ := by
  rcases hsource with ⟨Α, target, hs, he, hl⟩ | ⟨Α, inside, hf⟩
  · have htc := (hs.closed_iff hD).mp hτl
    exact BCValueDeadBorrow_of_subtypeTF hD hw.toL hτl (hs.toTransFreeRec hD hw hτl htc)
      (endable_live_deadBorrow hD ((BC.Subtype.wellFormedL_iff hD hs).mp hw.toL) htc he hl)
  · exact BCValueDeadBorrow_of_forgettable hf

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
    BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ τ_c τ_p := by
  exact hsource.deadBorrow hD hw hl (by rwa [BC.LftVar.toFree?_monadLift])

end BorrowCheck.LLBCA

end

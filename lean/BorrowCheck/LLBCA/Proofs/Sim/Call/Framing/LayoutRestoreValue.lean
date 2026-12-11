module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PathElemCases
public import BorrowCheck.LLBCA.Proofs.Typing.WellFormedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.LinkedSubtype
public import BorrowCheck.LLBCA.Proofs.Typing.Strictify
public import BorrowCheck.LLBCA.Proofs.Typing.StrictIslands
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutArgs
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceLayout
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatements
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture

/-!
# Restoring the layout annotations of a value

A value whose BC view is layout-equivalent to a BC value `u` (the views differ in their layout
annotations only) is an LLBCα subtype of a value whose view is exactly `u`, and which differs
from it only in the BC types it stores: the shown types of its borrows and loans, the
annotations of its bottoms and the type arguments of its ADT values. Its initial lifetimes, its
hidden lists, its anchors and its `var` payloads are kept. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Values up to their stored BC types -/

/-- The placeholder replacing the stored BC types in `Value.eraseTypes`. -/
def erasedType : BC.Ty := .tuple []

mutual
/-- Proof-only: `v` with every stored BC type replaced by `erasedType`, except inside the typed
    containers (pinned and cyclic mutable borrows, activated reserved loans and borrows, folded
    values), whose contents are kept as
    they are, as is the payload of a `var`. Two values with the same erasure differ in their
    stored BC types only, and only outside the typed containers. -/
def Value.eraseTypes : Value → Value
  | .lit s l => .lit s l
  | .var n v => .var n v
  | .tuple vs => .tuple (Values.eraseTypes vs)
  | .mutLoan vis ℓ α₀ α _ _ => .mutLoan vis ℓ α₀ α erasedType []
  | .mutBorrow ℓ α₀ α _ _ c => .mutBorrow ℓ α₀ α erasedType erasedType c.eraseTypes
  | .deadMutBorrow α _ _ _ _ none =>
      .deadMutBorrow α erasedType erasedType erasedType erasedType none
  | .deadMutBorrow α _ _ _ _ (some c) =>
      .deadMutBorrow α erasedType erasedType erasedType erasedType (some c.eraseTypes)
  | .cyclicMutLoan vis ℓ Α_c α _ _ => .cyclicMutLoan vis ℓ Α_c α erasedType []
  | .cyclicMutBorrow ℓ Α_c β _ _ _ _ c =>
      .cyclicMutBorrow ℓ Α_c β erasedType erasedType erasedType erasedType c
  | .pinnedMutBorrow ℓ α₀ β_c _ _ _ c =>
      .pinnedMutBorrow ℓ α₀ β_c erasedType erasedType erasedType c
  | .virtualMutLoan α₀ α c _ _ => .virtualMutLoan α₀ α c.eraseTypes erasedType []
  | .fakeMutLoan α c => .fakeMutLoan α c.eraseTypes
  | .shrLoan vis ℓ α c => .shrLoan vis ℓ α c.eraseTypes
  | .shrBorrow ℓ α₀ _ α _ => .shrBorrow ℓ α₀ erasedType α erasedType
  | .deadShrBorrow α _ _ none => .deadShrBorrow α erasedType erasedType none
  | .deadShrBorrow α _ _ (some c) => .deadShrBorrow α erasedType erasedType (some c.eraseTypes)
  | .resBorrow res ℓ α₀ α _ _ β₀ β _ _ =>
      .resBorrow res ℓ α₀ α erasedType [] β₀ β erasedType erasedType
  | .activatedResBorrow α _ β _ c => .activatedResBorrow α erasedType β erasedType c
  | .cyclicResBorrow ℓ Α_c β₀ β _ _ _ _ =>
      .cyclicResBorrow ℓ Α_c β₀ β erasedType erasedType erasedType []
  | .resLoan res ℓ α₀ α _ c vis β₀ β _ _ =>
      .resLoan res ℓ α₀ α erasedType c.eraseTypes vis β₀ β erasedType []
  | .activatedResLoan α _ _ β _ c =>
      .activatedResLoan α erasedType erasedType β erasedType c
  | .cyclicResLoan vis ℓ Α_c β₀ β _ _ c =>
      .cyclicResLoan vis ℓ Α_c β₀ β erasedType [] c.eraseTypes
  | .box c => .box c.eraseTypes
  | .adt T n true αs _ vs ηs ζ φ => .adt T n true αs [] (Values.eraseTypes vs) ηs ζ φ
  | .adt T n false αs _ vs ηs ζ φ => .adt T n false αs [] vs ηs ζ φ
  | .bot none _ => .bot none erasedType
  | .bot (some c) _ => .bot (some c.eraseTypes) erasedType
  | .fnPtr f _ _ _ => .fnPtr f [] erasedType erasedType
  | .ifThenElse s b c _ _ => .ifThenElse s b c.eraseTypes erasedType erasedType
  | .variants T n _ vs V => .variants T n [] (Values.eraseTypes vs) (V.map fun _ => none)

def Values.eraseTypes : List Value → List Value
  | [] => []
  | v :: vs => v.eraseTypes :: Values.eraseTypes vs
end

theorem Values.eraseTypes_eq_map (vs : List Value) :
    Values.eraseTypes vs = vs.map Value.eraseTypes := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.eraseTypes, List.map_cons, ih]

mutual
theorem Value.initLfts_eraseTypes : ∀ v : Value, v.eraseTypes.initLfts = v.initLfts
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none
  | .deadMutBorrow _ _ _ _ _ (some _) | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .virtualMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .deadShrBorrow _ _ _ (some _) | .resBorrow ..
  | .activatedResBorrow .. | .cyclicResBorrow ..
  | .activatedResLoan .. | .cyclicResLoan .. | .bot none _ | .bot (some _) _ | .fnPtr .. => by
      simp only [Value.eraseTypes, Value.initLfts]
  | .mutBorrow _ _ _ _ _ c | .fakeMutLoan _ c | .shrLoan _ _ _ c | .box c
  | .ifThenElse _ _ c _ _ => by
      simp only [Value.eraseTypes, Value.initLfts, Value.initLfts_eraseTypes c]
  | .resLoan res _ _ _ _ c _ _ _ _ _ => by
      simp only [Value.eraseTypes, Value.initLfts, Value.initLfts_eraseTypes c]
  | .tuple vs => by
      simp only [Value.eraseTypes, Value.initLfts, Values.initLfts_eraseTypes vs]
  | .adt _ _ cons _ _ vs _ _ _ => by
      cases cons with
      | false => simp only [Value.eraseTypes, Value.initLfts]
      | true => simp only [Value.eraseTypes, Value.initLfts, Values.initLfts_eraseTypes vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.eraseTypes, Value.initLfts, Values.initLfts_eraseTypes vs, List.length_map]

theorem Values.initLfts_eraseTypes :
    ∀ vs : List Value, Values.initLfts (Values.eraseTypes vs) = Values.initLfts vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseTypes, Values.initLfts, Value.initLfts_eraseTypes v,
        Values.initLfts_eraseTypes vs]
end

mutual
theorem Value.hidden_eraseTypes : ∀ v : Value, v.eraseTypes.hidden = v.hidden
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _
  | .fnPtr .. | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .adt _ _ false _ _ _ _ _ _ => by
      simp only [Value.eraseTypes, Value.hidden]
  | .mutBorrow _ _ _ _ _ c
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .shrLoan _ _ _ c
  | .activatedResBorrow _ _ _ _ c | .resLoan _ _ _ _ _ c _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ c | .cyclicResLoan _ _ _ _ _ _ _ c | .box c
  | .bot (some c) _ | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c)
  | .ifThenElse _ _ c _ _ => by
      simp only [Value.eraseTypes, Value.hidden, Value.hidden_eraseTypes c]
  | .tuple vs | .adt _ _ true _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [Value.eraseTypes, Value.hidden, Values.hidden_eraseTypes vs]

theorem Values.hidden_eraseTypes :
    ∀ vs : List Value, Values.hidden (Values.eraseTypes vs) = Values.hidden vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseTypes, Values.hidden, Value.hidden_eraseTypes v,
        Values.hidden_eraseTypes vs]
end

mutual
theorem Value.anchorsHidden_eraseTypes :
    ∀ v : Value, v.eraseTypes.AnchorsHidden ↔ v.AnchorsHidden
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none
  | .deadMutBorrow _ _ _ _ _ (some _) | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .deadShrBorrow _ _ _ (some _) | .resBorrow .. | .cyclicResBorrow ..
  | .bot none _ | .bot (some _) _
  | .fnPtr .. | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .adt _ _ false _ _ _ _ _ _ => by
      simp only [Value.eraseTypes, Value.AnchorsHidden]
  | .mutBorrow _ _ _ _ _ c
  | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .shrLoan _ _ _ c
  | .activatedResBorrow _ _ _ _ c | .resLoan _ _ _ _ _ c _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ c | .cyclicResLoan _ _ _ _ _ _ _ c | .box c
  | .ifThenElse _ _ c _ _ => by
      simp only [Value.eraseTypes, Value.AnchorsHidden, Value.anchorsHidden_eraseTypes c]
  | .tuple vs | .adt _ _ true _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [Value.eraseTypes, Value.AnchorsHidden, Values.anchorsHidden_eraseTypes vs]

theorem Values.anchorsHidden_eraseTypes :
    ∀ vs : List Value, Values.AnchorsHidden (Values.eraseTypes vs) ↔ Values.AnchorsHidden vs
  | [] => Iff.rfl
  | v :: vs => by
      simp only [Values.eraseTypes, Values.AnchorsHidden, Value.anchorsHidden_eraseTypes v,
        Values.anchorsHidden_eraseTypes vs]
end

mutual
theorem Value.anchorsDead_eraseTypes (Γ : BC.LftCtx) :
    ∀ v : Value, v.eraseTypes.AnchorsDead Γ ↔ v.AnchorsDead Γ
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none
  | .deadMutBorrow _ _ _ _ _ (some _) | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .deadShrBorrow _ _ _ (some _) | .resBorrow .. | .cyclicResBorrow ..
  | .bot none _ | .bot (some _) _
  | .fnPtr .. | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .activatedResBorrow ..
  | .activatedResLoan .. | .adt _ _ false _ _ _ _ _ _ => by
      simp only [Value.eraseTypes, Value.AnchorsDead]
  | .mutBorrow _ _ _ _ _ c | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c | .shrLoan _ _ _ c
  | .resLoan _ _ _ _ _ c _ _ _ _ _ | .cyclicResLoan _ _ _ _ _ _ _ c | .box c
  | .ifThenElse _ _ c _ _ => by
      simp only [Value.eraseTypes, Value.AnchorsDead, Value.anchorsDead_eraseTypes Γ c]
  | .tuple vs | .adt _ _ true _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [Value.eraseTypes, Value.AnchorsDead, Values.anchorsDead_eraseTypes Γ vs]

theorem Values.anchorsDead_eraseTypes (Γ : BC.LftCtx) :
    ∀ vs : List Value, Values.AnchorsDead Γ (Values.eraseTypes vs) ↔ Values.AnchorsDead Γ vs
  | [] => Iff.rfl
  | v :: vs => by
      simp only [Values.eraseTypes, Values.AnchorsDead, Value.anchorsDead_eraseTypes Γ v,
        Values.anchorsDead_eraseTypes Γ vs]
end

mutual
theorem Value.anchorsContained_eraseTypes (Γ : BC.LftCtx) :
    ∀ v : Value, v.eraseTypes.AnchorsContained Γ ↔ v.AnchorsContained Γ
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _
  | .fnPtr .. | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .activatedResBorrow ..
  | .activatedResLoan .. | .adt _ _ false _ _ _ _ _ _ => by
      simp only [Value.eraseTypes, Value.AnchorsContained]
  | .fakeMutLoan _ c | .shrLoan _ _ _ c | .box c | .ifThenElse _ _ c _ _ | .bot (some c) _
  | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c) => by
      simp only [Value.eraseTypes, Value.AnchorsContained, Value.anchorsContained_eraseTypes Γ c]
  | .mutBorrow _ α₀ _ _ _ c | .virtualMutLoan α₀ _ c _ _ | .resLoan _ _ α₀ _ _ c _ _ _ _ _ => by
      simp only [Value.eraseTypes, Value.AnchorsContained,
        Value.anchorsDead_eraseTypes (Γ.killOpt (some α₀)) c, Value.anchorsContained_eraseTypes Γ c]
  | .cyclicResLoan _ _ _ _ _ _ _ c => by
      simp only [Value.eraseTypes, Value.AnchorsContained, Value.anchorsDead_eraseTypes Γ c,
        Value.anchorsContained_eraseTypes Γ c]
  | .tuple vs | .adt _ _ true _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [Value.eraseTypes, Value.AnchorsContained, Values.anchorsContained_eraseTypes Γ vs]

theorem Values.anchorsContained_eraseTypes (Γ : BC.LftCtx) :
    ∀ vs : List Value,
      Values.AnchorsContained Γ (Values.eraseTypes vs) ↔ Values.AnchorsContained Γ vs
  | [] => Iff.rfl
  | v :: vs => by
      simp only [Values.eraseTypes, Values.AnchorsContained, Value.anchorsContained_eraseTypes Γ v,
        Values.anchorsContained_eraseTypes Γ vs]
end

/-- Two values with the same erasure keep each other's dead and contained fold anchors. -/
theorem Value.acKept_of_eraseTypes {v w : Value} (h : w.eraseTypes = v.eraseTypes) :
    v.ACKept w := fun {Γa} hd =>
  ⟨(Value.anchorsDead_eraseTypes Γa w).1
      (h ▸ (Value.anchorsDead_eraseTypes Γa v).2 hd),
    fun hc => (Value.anchorsContained_eraseTypes Γa w).1
      (h ▸ (Value.anchorsContained_eraseTypes Γa v).2 hc)⟩

theorem Value.eraseTypes_eq_var {v : Value} {n : String} {x : Value}
    (h : v.eraseTypes = .var n x) : v = .var n x := by
  cases v with
  | var n' x' => simpa only [Value.eraseTypes] using h
  | lit | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o =>
      cases o with
      | none => simp [Value.eraseTypes] at h
      | some c => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none => simp [Value.eraseTypes] at h
      | some c => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | _ => simp [Value.eraseTypes] at h
  | bot o τ =>
      cases o with
      | none => simp [Value.eraseTypes] at h
      | some c => simp [Value.eraseTypes] at h

/-- Away from a `var` and the typed containers, the children of the erasure are the erasures of
    the children. -/
theorem Value.childAt_eraseTypes {v : Value} (hv : ∀ n x, v ≠ .var n x)
    (hc : ¬ v.IsContentContainer) (e : PathElem) :
    v.eraseTypes.childAt e = (v.childAt e).map Value.eraseTypes := by
  cases v with
  | var n x => exact absurd rfl (hv n x)
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.eraseTypes, Value.childAt, Values.eraseTypes_eq_map,
            List.getElem?_map]
      | deref | loan | bot | var | cycle | ifThenElse => rfl
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | false => simp [Value.IsContentContainer] at hc
      | true =>
          cases e with
          | field i =>
              simp only [Value.eraseTypes, Value.childAt, Values.eraseTypes_eq_map,
                List.getElem?_map]
          | deref | loan | bot | var | cycle | ifThenElse => rfl
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.eraseTypes, Value.childAt, Values.eraseTypes_eq_map,
            List.getElem?_map]
      | deref | loan | bot | var | cycle | ifThenElse => rfl
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow =>
      simp [Value.IsContentContainer] at hc
  | bot o τ =>
      cases o with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => rfl
      | some c =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  | deadMutBorrow α p₀ p c₀ c o =>
      cases o with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => rfl
      | some c =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => rfl
      | some c =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  | lit | mutLoan | mutBorrow | cyclicMutLoan | virtualMutLoan | fakeMutLoan
  | shrLoan | shrBorrow | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan
  | box | fnPtr | ifThenElse =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => rfl

/-- The children of the erasure of a typed container are its children. -/
theorem Value.childAt_eraseTypes_container {v : Value} (hc : v.IsContentContainer)
    (e : PathElem) : v.eraseTypes.childAt e = v.childAt e := by
  cases v with
  | adt T n cons =>
      cases cons with
      | false => cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
      | true => simp [Value.IsContentContainer] at hc
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow =>
      cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  | _ => simp [Value.IsContentContainer] at hc

/-- The erasure keeps the typed containers. -/
theorem Value.isContentContainer_eraseTypes (v : Value) :
    v.eraseTypes.IsContentContainer ↔ v.IsContentContainer := by
  cases v with
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes, Value.IsContentContainer]
  | bot o => cases o with | none | some => simp [Value.eraseTypes, Value.IsContentContainer]
  | deadMutBorrow α p₀ p c₀ c o =>
      cases o with | none | some => simp [Value.eraseTypes, Value.IsContentContainer]
  | deadShrBorrow α τ₀ τ o =>
      cases o with | none | some => simp [Value.eraseTypes, Value.IsContentContainer]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes, Value.IsContentContainer]

/-- **A `var` payload of a value is one of every value with the same erasure.** -/
theorem Read.var_of_eraseTypes {n : String} {x : Value} :
    ∀ {P : PathElems} {v w : Value}, w.eraseTypes = v.eraseTypes → Read w P (.var n x) →
      ∃ P', Read v P' (.var n x)
  | [], v, w, he, hr => by
      have hw : Value.var n x = w := hr.det (.base rfl rfl)
      subst hw
      exact ⟨[], .base rfl (Value.eraseTypes_eq_var he.symm).symm⟩
  | e :: P, v, w, he, hr => by
      by_cases hwv : ∃ n' x', w = .var n' x'
      · obtain ⟨n', x', rfl⟩ := hwv
        have hv : v = .var n' x' := Value.eraseTypes_eq_var (by simpa [Value.eraseTypes] using he.symm)
        exact ⟨e :: P, hv ▸ hr⟩
      · simp only [not_exists] at hwv
        have hvv : ∀ n' x', v ≠ .var n' x' := by
          intro n' x' hv
          subst hv
          exact hwv n' x' (Value.eraseTypes_eq_var (by simpa [Value.eraseTypes] using he))
        obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
        by_cases hct : w.IsContentContainer
        · have hct' : v.IsContentContainer := by
            rw [← Value.isContentContainer_eraseTypes, ← he, Value.isContentContainer_eraseTypes]
            exact hct
          have hcv : v.childAt e = some c := by
            rw [← Value.childAt_eraseTypes_container hct', ← he,
              Value.childAt_eraseTypes_container hct, hc]
          exact ⟨e :: P, Read.cons_iff.mpr ⟨c, hcv, hrc⟩⟩
        have hct' : ¬ v.IsContentContainer := by
          rw [← Value.isContentContainer_eraseTypes, ← he, Value.isContentContainer_eraseTypes]
          exact hct
        have hcv : v.eraseTypes.childAt e = some c.eraseTypes := by
          rw [← he, Value.childAt_eraseTypes hwv hct, hc]
          rfl
        rw [Value.childAt_eraseTypes hvv hct'] at hcv
        obtain ⟨c', hc', hce⟩ := Option.map_eq_some_iff.mp hcv
        obtain ⟨P', hr'⟩ := Read.var_of_eraseTypes hce.symm hrc
        exact ⟨e :: P', Read.cons_iff.mpr ⟨c', hc', hr'⟩⟩

/-! ### Strictification keeps what the erasure keeps -/

mutual
theorem Value.initLfts_strictView : ∀ v : Value, v.strictView.initLfts = v.initLfts
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .shrBorrow .. | .deadShrBorrow _ _ _ none
  | .resBorrow .. | .cyclicResBorrow .. | .cyclicResLoan .. | .bot none _ | .fnPtr .. => by
      simp only [Value.strictView]
  | .virtualMutLoan .. | .activatedResBorrow .. | .activatedResLoan .. | .bot (some _) _
  | .deadMutBorrow _ _ _ _ _ (some _) | .deadShrBorrow _ _ _ (some _) => by
      simp only [Value.strictView, Value.initLfts]
  | .mutBorrow _ _ _ _ _ c | .fakeMutLoan _ c | .box c | .ifThenElse _ _ c _ _
  | .resLoan _ _ _ _ _ c _ _ _ _ _ => by
      simp only [Value.strictView, Value.initLfts, Value.initLfts_strictView c]
  | .shrLoan vis _ α c => by
      cases vis with
      | true => simp only [Value.strictView, Value.initLfts, Value.initLfts_strictView c]
      | false =>
          cases α with
          | none => simp only [Value.strictView, Value.initLfts, Value.initLfts_strictView c]
          | some a => simp only [Value.strictView, Value.initLfts, Value.initLfts_strictView c]
  | .tuple vs => by
      simp only [Value.strictView, Value.initLfts, Values.initLfts_strictView vs]
  | .adt _ _ cons _ _ vs _ _ _ => by
      cases cons with
      | false => simp only [Value.strictView, Value.initLfts]
      | true => simp only [Value.strictView, Value.initLfts, Values.initLfts_strictView vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.strictView, Value.initLfts, Values.initLfts_strictView vs]

theorem Values.initLfts_strictView :
    ∀ vs : List Value, Values.initLfts (Values.strictView vs) = Values.initLfts vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.strictView, Values.initLfts, Value.initLfts_strictView v,
        Values.initLfts_strictView vs]
end

mutual
theorem Value.hidden_strictView : ∀ v : Value, v.strictView.hidden = v.hidden
  | .lit .. | .var .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .shrBorrow .. | .deadShrBorrow _ _ _ none
  | .resBorrow .. | .cyclicResBorrow .. | .cyclicResLoan .. | .bot none _ | .fnPtr .. => by
      simp only [Value.strictView]
  | .mutBorrow _ _ _ _ _ c | .virtualMutLoan _ _ c _ _ | .fakeMutLoan _ c
  | .activatedResBorrow _ _ _ _ c | .resLoan _ _ _ _ _ c _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ c | .box c | .bot (some c) _
  | .deadMutBorrow _ _ _ _ _ (some c) | .deadShrBorrow _ _ _ (some c)
  | .ifThenElse _ _ c _ _ => by
      simp only [Value.strictView, Value.hidden, Value.hidden_strictView c]
  | .shrLoan vis _ α c => by
      cases vis with
      | true => simp only [Value.strictView, Value.hidden, Value.hidden_strictView c]
      | false =>
          cases α with
          | none => simp only [Value.strictView, Value.hidden, Value.hidden_strictView c]
          | some a => simp only [Value.strictView, Value.hidden, Value.hidden_strictView c]
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [Value.strictView, Value.hidden, Values.hidden_strictView vs]

theorem Values.hidden_strictView :
    ∀ vs : List Value, Values.hidden (Values.strictView vs) = Values.hidden vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.strictView, Values.hidden, Value.hidden_strictView v,
        Values.hidden_strictView vs]
end

mutual
theorem Value.anchorsHidden_strictView :
    ∀ v : Value, v.AnchorsHidden → v.strictView.AnchorsHidden
  | .lit .., h | .var .., h | .mutLoan .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .cyclicMutLoan .., h
  | .cyclicMutBorrow .., h | .pinnedMutBorrow .., h | .shrBorrow .., h
  | .deadShrBorrow _ _ _ none, h
  | .resBorrow .., h | .cyclicResBorrow .., h | .cyclicResLoan .., h | .bot none _, h
  | .fnPtr .., h => by
      simpa only [Value.strictView] using h
  | .mutBorrow _ _ _ _ _ c, h | .virtualMutLoan _ _ c _ _, h | .fakeMutLoan _ c, h
  | .activatedResBorrow _ _ _ _ c, h | .resLoan _ _ _ _ _ c _ _ _ _ _, h
  | .activatedResLoan _ _ _ _ _ c, h | .box c, h | .ifThenElse _ _ c _ _, h => by
      simp only [Value.strictView, Value.AnchorsHidden] at h ⊢
      exact Value.anchorsHidden_strictView c h
  | .bot (some c) _, _ | .deadMutBorrow _ _ _ _ _ (some c), _ | .deadShrBorrow _ _ _ (some c), _ => by
      simp only [Value.strictView, Value.AnchorsHidden]
  | .shrLoan vis _ α c, h => by
      cases vis with
      | true =>
          simp only [Value.strictView, Value.AnchorsHidden] at h ⊢
          exact Value.anchorsHidden_strictView c h
      | false =>
          cases α with
          | none =>
              simp only [Value.strictView, Value.AnchorsHidden] at h ⊢
              exact Value.anchorsHidden_strictView c h
          | some a =>
              simp only [Value.strictView, Value.AnchorsHidden] at h ⊢
              exact Value.anchorsHidden_strictView c h
  | .tuple vs, h | .variants _ _ _ vs _, h => by
      simp only [Value.strictView, Value.AnchorsHidden] at h ⊢
      exact Values.anchorsHidden_strictView vs h
  | .adt _ _ _ _ _ vs _ _ _, h => by
      simp only [Value.strictView, Value.AnchorsHidden] at h ⊢
      exact ⟨h.1, Values.anchorsHidden_strictView vs h.2⟩

theorem Values.anchorsHidden_strictView :
    ∀ vs : List Value, Values.AnchorsHidden vs → Values.AnchorsHidden (Values.strictView vs)
  | [], _ => trivial
  | v :: vs, h => by
      simp only [Values.strictView, Values.AnchorsHidden] at h ⊢
      exact ⟨Value.anchorsHidden_strictView v h.1, Values.anchorsHidden_strictView vs h.2⟩
end

theorem Values.strictView_eq_map (vs : List Value) :
    Values.strictView vs = vs.map Value.strictView := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.strictView, List.map_cons, ih]

/-- A child of the strictification is a child of the value or its strictification, or the
    value is a dropped hidden empty shared loan. -/
theorem Value.childAt_strictView {v c' : Value} {e : PathElem}
    (h : v.strictView.childAt e = some c') :
    (∃ c, v.childAt e = some c ∧ (c' = c.strictView ∨ c' = c)) ∨
      ∃ ℓ c, v = .shrLoan false ℓ none c ∧ c.strictView.childAt e = some c' := by
  cases v with
  | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | shrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | fnPtr =>
      exact .inl ⟨c', by simpa only [Value.strictView] using h, .inr rfl⟩
  | deadMutBorrow α p₀ p c₀ cτ o =>
      cases o with
      | none => exact .inl ⟨c', by simpa only [Value.strictView] using h, .inr rfl⟩
      | some c =>
          cases e with
          | bot =>
              simp only [Value.strictView, Value.childAt, Option.some.injEq] at h
              exact .inl ⟨_, rfl, .inl h.symm⟩
          | deref | loan | var | cycle | field | ifThenElse =>
              simp [Value.strictView, Value.childAt] at h
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none => exact .inl ⟨c', by simpa only [Value.strictView] using h, .inr rfl⟩
      | some c =>
          cases e with
          | bot =>
              simp only [Value.strictView, Value.childAt, Option.some.injEq] at h
              exact .inl ⟨_, rfl, .inl h.symm⟩
          | deref | loan | var | cycle | field | ifThenElse =>
              simp [Value.strictView, Value.childAt] at h
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.strictView, Value.childAt, Values.strictView_eq_map,
            List.getElem?_map, Option.map_eq_some_iff] at h
          obtain ⟨c, hc, rfl⟩ := h
          exact .inl ⟨c, hc, .inl rfl⟩
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.strictView, Value.childAt] at h
  | adt T n cons αs τs vs ηs ζ φ | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.strictView, Value.childAt, Values.strictView_eq_map,
            List.getElem?_map, Option.map_eq_some_iff] at h
          obtain ⟨c, hc, rfl⟩ := h
          exact .inl ⟨c, hc, .inl rfl⟩
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.strictView, Value.childAt] at h
  | mutBorrow | box =>
      cases e with
      | deref =>
          simp only [Value.strictView, Value.childAt, Option.some.injEq] at h
          exact .inl ⟨_, rfl, .inl h.symm⟩
      | loan | bot | var | cycle | field | ifThenElse => simp [Value.strictView, Value.childAt] at h
  | virtualMutLoan | fakeMutLoan | activatedResBorrow | resLoan | activatedResLoan =>
      cases e with
      | loan =>
          simp only [Value.strictView, Value.childAt, Option.some.injEq] at h
          exact .inl ⟨_, rfl, .inl h.symm⟩
      | deref | bot | var | cycle | field | ifThenElse =>
          simp [Value.strictView, Value.childAt] at h
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          simp only [Value.strictView, Value.childAt, Option.some.injEq] at h
          exact .inl ⟨_, rfl, .inl h.symm⟩
      | deref | loan | bot | var | cycle | field => simp [Value.strictView, Value.childAt] at h
  | bot o τ =>
      cases o with
      | none => exact .inl ⟨c', by simpa only [Value.strictView] using h, .inr rfl⟩
      | some c =>
          cases e with
          | bot =>
              simp only [Value.strictView, Value.childAt, Option.some.injEq] at h
              exact .inl ⟨_, rfl, .inl h.symm⟩
          | deref | loan | var | cycle | field | ifThenElse =>
              simp [Value.strictView, Value.childAt] at h
  | shrLoan vis ℓ α c =>
      cases vis with
      | true =>
          cases e with
          | loan =>
              simp only [Value.strictView, Value.childAt, Option.some.injEq] at h
              exact .inl ⟨_, rfl, .inl h.symm⟩
          | deref | bot | var | cycle | field | ifThenElse =>
              simp [Value.strictView, Value.childAt] at h
      | false =>
          cases α with
          | none => exact .inr ⟨ℓ, c, rfl, by simpa only [Value.strictView] using h⟩
          | some a =>
              cases e with
              | loan =>
                  simp only [Value.strictView, Value.childAt, Option.some.injEq] at h
                  exact .inl ⟨_, rfl, .inl h.symm⟩
              | deref | bot | var | cycle | field | ifThenElse =>
                  simp [Value.strictView, Value.childAt] at h

theorem Value.strictView_eq_var {v : Value} {n : String} {x : Value}
    (h : v.strictView = .var n x) :
    v = .var n x ∨ ∃ ℓ c, v = .shrLoan false ℓ none c ∧ c.strictView = .var n x := by
  cases v with
  | var n' x' => exact .inl (by simpa only [Value.strictView] using h)
  | lit | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | shrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | fnPtr
  | tuple | variants | adt | mutBorrow | box | virtualMutLoan | fakeMutLoan | activatedResBorrow
  | resLoan | activatedResLoan | ifThenElse =>
      simp [Value.strictView] at h
  | deadMutBorrow α p₀ p c₀ c o =>
      cases o with
      | none => simp [Value.strictView] at h
      | some c => simp [Value.strictView] at h
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none => simp [Value.strictView] at h
      | some c => simp [Value.strictView] at h
  | bot o τ =>
      cases o with
      | none => simp [Value.strictView] at h
      | some c => simp [Value.strictView] at h
  | shrLoan vis ℓ α c =>
      cases vis with
      | true => simp [Value.strictView] at h
      | false =>
          cases α with
          | none => exact .inr ⟨ℓ, c, rfl, by simpa only [Value.strictView] using h⟩
          | some a => simp [Value.strictView] at h

/-- **A `var` payload of the strictification is one of the value.** -/
theorem Read.var_of_strictView {n : String} {x : Value} :
    ∀ (v : Value) {P : PathElems}, Read v.strictView P (.var n x) → ∃ P', Read v P' (.var n x)
  | v, [], hr => by
      have hv : Value.var n x = v.strictView := hr.det (.base rfl rfl)
      rcases Value.strictView_eq_var hv.symm with hv' | ⟨ℓ, c, rfl, hc⟩
      · exact ⟨[], .base rfl hv'.symm⟩
      · obtain ⟨P', hr'⟩ := Read.var_of_strictView c (P := []) (.base rfl hc.symm)
        exact ⟨.loan :: P', Read.cons_iff.mpr ⟨c, rfl, hr'⟩⟩
  | v, e :: P, hr => by
      obtain ⟨c', hc', hrc⟩ := Read.cons_iff.mp hr
      rcases Value.childAt_strictView hc' with ⟨c, hc, hcc | hcc⟩ | ⟨ℓ, c, rfl, hc⟩
      · subst hcc
        obtain ⟨P', hr'⟩ := Read.var_of_strictView c hrc
        exact ⟨e :: P', Read.cons_iff.mpr ⟨c, hc, hr'⟩⟩
      · subst hcc
        exact ⟨e :: P, Read.cons_iff.mpr ⟨c', hc, hrc⟩⟩
      · obtain ⟨P', hr'⟩ := Read.var_of_strictView c (P := e :: P)
          (Read.cons_iff.mpr ⟨c', hc, hrc⟩)
        exact ⟨.loan :: P', Read.cons_iff.mpr ⟨c, rfl, hr'⟩⟩
termination_by v => sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    first
    | (have := Value.sizeOf_childAt hc; omega)
    | simp_wf

/-! ### BC values up to their layout annotations -/

section
variable {D : BC.DeclCtx}

/-- The target of a layout equivalence from a well-formed type is well formed, and the two are
    subtypes of each other in every mode. -/
theorem BC.Ty.LayoutEquivalent.restoreFacts (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {τ τ' : BC.Ty} (hw : τ.WellFormed D Δ) (h : BC.Ty.LayoutEquivalent D τ τ') :
    τ'.WellFormed D Δ ∧ ∀ (Γ : BC.LftCtx) (Α : BC.LftSet) (m : BC.SubtypeMode),
      BC.SubtypeM D Δ Γ Α m τ τ' ∧ BC.SubtypeM D Δ Γ Α m τ' τ := by
  have hc : τ.Closed := hw.closed _
  have hc' : τ'.Closed := (h.closed_iff hD).mp hc
  have hl' := Call.layout_wellFormed hD h hw.toL hc
  exact ⟨hl'.toWF hc', fun Γ Α m => h.subtypeRecCS hD m Δ Γ Α hc hc' hw.toL hl'⟩

theorem BC.Ty.LayoutEquivalent.inv_lit {t : BC.Literal.Ty} {u : BC.Ty}
    (h : BC.Ty.LayoutEquivalent D (.lit t) u) : u = .lit t := by
  cases h with
  | refl he => exact he.symm
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv
  | resLoan hv | box hv | adt hv | cons hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_var {a : String} {u : BC.Ty}
    (h : BC.Ty.LayoutEquivalent D (.var a) u) : u = .var a := by
  cases h with
  | refl he => exact he.symm
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv
  | resLoan hv | box hv | adt hv | cons hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_symbolic {s : BC.SymbolicId} {t : BC.Literal.Ty}
    {u : BC.Ty} (h : BC.Ty.LayoutEquivalent D (.symbolic s t) u) : u = .symbolic s t := by
  cases h with
  | refl he => exact he.symm
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv
  | resLoan hv | box hv | adt hv | cons hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_tuple {ts : List BC.Ty} {u : BC.Ty}
    (h : BC.Ty.LayoutEquivalent D (.tuple ts) u) :
    ∃ us, u = .tuple us ∧ ∃ hlen : ts.length = us.length,
      ∀ i (hi : i < ts.length), BC.Ty.LayoutEquivalent D ts[i] us[i] := by
  cases h with
  | refl he => exact ⟨ts, he.symm, rfl, fun i hi => .refl rfl⟩
  | tuple hv hw hlen hs =>
      cases hv
      exact ⟨_, hw, hlen, hs⟩
  | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv | resLoan hv
  | box hv | adt hv | cons hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_mutBorrow {α : Option BC.LftVar} {p c : BC.Ty}
    {u : BC.Ty} (h : BC.Ty.LayoutEquivalent D (.mutBorrow α p c) u) :
    ∃ p' c', u = .mutBorrow α p' c' ∧ BC.Ty.LayoutEquivalent D p p' ∧
      BC.Ty.LayoutEquivalent D c c' := by
  cases h with
  | refl he => exact ⟨p, c, he.symm, .refl rfl, .refl rfl⟩
  | mutBorrow hv hw hp hc =>
      cases hv
      exact ⟨_, _, hw, hp, hc⟩
  | tuple hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv | resLoan hv | box hv
  | adt hv | cons hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_shrBorrow {α : Option BC.LftVar} {a : BC.Ty}
    {u : BC.Ty} (h : BC.Ty.LayoutEquivalent D (.shrBorrow α a) u) :
    ∃ b, u = .shrBorrow α b ∧ BC.Ty.LayoutEquivalent D a b := by
  cases h with
  | refl he => exact ⟨a, he.symm, .refl rfl⟩
  | shrBorrow hv hw hab =>
      cases hv
      exact ⟨_, hw, hab⟩
  | tuple hv | mutBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv | resLoan hv | box hv
  | adt hv | cons hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_mutLoan {α : Option BC.LftVar} {a : BC.Ty}
    {u : BC.Ty} (h : BC.Ty.LayoutEquivalent D (.mutLoan α a) u) :
    ∃ b, u = .mutLoan α b ∧ BC.Ty.LayoutEquivalent D a b := by
  cases h with
  | refl he => exact ⟨a, he.symm, .refl rfl⟩
  | mutLoan hv hw hab =>
      cases hv
      exact ⟨_, hw, hab⟩
  | tuple hv | mutBorrow hv | shrBorrow hv | shrLoan hv | resBorrow hv | resLoan hv | box hv
  | adt hv | cons hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_shrLoan {α : Option BC.LftVar} {a : BC.Ty}
    {u : BC.Ty} (h : BC.Ty.LayoutEquivalent D (.shrLoan α a) u) :
    ∃ b, u = .shrLoan α b ∧ BC.Ty.LayoutEquivalent D a b := by
  cases h with
  | refl he => exact ⟨a, he.symm, .refl rfl⟩
  | shrLoan hv hw hab =>
      cases hv
      exact ⟨_, hw, hab⟩
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | resBorrow hv | resLoan hv | box hv
  | adt hv | cons hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_box {a : BC.Ty}
    {u : BC.Ty} (h : BC.Ty.LayoutEquivalent D (.box a) u) :
    ∃ b, u = .box b ∧ BC.Ty.LayoutEquivalent D a b := by
  cases h with
  | refl he => exact ⟨a, he.symm, .refl rfl⟩
  | box hv hw hab =>
      cases hv
      exact ⟨_, hw, hab⟩
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv
  | resLoan hv | adt hv | cons hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_bot {a : BC.Ty}
    {u : BC.Ty} (h : BC.Ty.LayoutEquivalent D (.bot a) u) :
    ∃ b, u = .bot b ∧ (BC.Ty.LayoutEquivalent D (.bot a) (.bot b)) ∧
      (a = b ∨ BC.Compat D a b) := by
  cases h with
  | refl he => exact ⟨a, he.symm, .refl rfl, .inl rfl⟩
  | bot hv hw hab =>
      cases hv
      subst hw
      exact ⟨_, rfl, .bot rfl rfl hab, .inr hab⟩
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv
  | resLoan hv | box hv | adt hv | cons hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_resBorrow {α β : Option BC.LftVar} {p f : BC.Ty}
    {u : BC.Ty} (h : BC.Ty.LayoutEquivalent D (.resBorrow α p β f) u) :
    ∃ p' f', u = .resBorrow α p' β f' ∧ BC.Ty.LayoutEquivalent D p p' ∧
      BC.Ty.LayoutEquivalent D f f' := by
  cases h with
  | refl he => exact ⟨p, f, he.symm, .refl rfl, .refl rfl⟩
  | resBorrow hv hw hp hf =>
      cases hv
      exact ⟨_, _, hw, hp, hf⟩
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resLoan hv | box hv
  | adt hv | cons hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_resLoan {α β : Option BC.LftVar} {p c f : BC.Ty}
    {u : BC.Ty} (h : BC.Ty.LayoutEquivalent D (.resLoan α p c β f) u) :
    ∃ p' c' f', u = .resLoan α p' c' β f' ∧ BC.Ty.LayoutEquivalent D p p' ∧
      BC.Ty.LayoutEquivalent D c c' ∧ BC.Ty.LayoutEquivalent D f f' := by
  cases h with
  | refl he => exact ⟨p, c, f, he.symm, .refl rfl, .refl rfl, .refl rfl⟩
  | resLoan hv hw hp hc hf =>
      cases hv
      exact ⟨_, _, _, hw, hp, hc, hf⟩
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv | box hv
  | adt hv | cons hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_adt {T : String} {αs : List (Option BC.LftVar)}
    {ts : List BC.Ty} {u : BC.Ty} (h : BC.Ty.LayoutEquivalent D (.adt T αs ts) u) :
    ∃ us, u = .adt T αs us ∧ ∃ hlen : ts.length = us.length,
      ∀ i (hi : i < ts.length), BC.Ty.LayoutEquivalent D ts[i] us[i] := by
  cases h with
  | refl he => exact ⟨ts, he.symm, rfl, fun i hi => .refl rfl⟩
  | adt hv hw _ hlen hs =>
      cases hv
      exact ⟨_, hw, hlen, hs⟩
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv
  | resLoan hv | box hv | cons hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_cons {T : String} {n : Nat} {ts vs : List BC.Ty}
    {u : BC.Ty} (h : BC.Ty.LayoutEquivalent D (.cons T n ts vs) u) :
    ∃ us ws, u = .cons T n us ws ∧ (ts = us ∨ ∃ hlenτ : ts.length = us.length,
      ∀ i (hi : i < ts.length), BC.Compat D ts[i] us[i]) ∧ ∃ hlen : vs.length = ws.length,
      ∀ i (hi : i < vs.length), BC.Ty.LayoutEquivalent D vs[i] ws[i] := by
  cases h with
  | refl he => exact ⟨ts, vs, he.symm, .inl rfl, rfl, fun i hi => .refl rfl⟩
  | cons hv hw hlenτ hτ hlen hs =>
      cases hv
      exact ⟨_, _, hw, .inr ⟨hlenτ, hτ⟩, hlen, hs⟩
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv
  | resLoan hv | box hv | adt hv | bot hv | fnPtr hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_ifThenElse {s : BC.SymbolicId} {a b : BC.Ty}
    {u : BC.Ty} (h : BC.Ty.LayoutEquivalent D (.ifThenElse s a b) u) :
    ∃ a' b', u = .ifThenElse s a' b' ∧ BC.Ty.LayoutEquivalent D a a' ∧
      BC.Ty.LayoutEquivalent D b b' := by
  cases h with
  | refl he => exact ⟨a, b, he.symm, .refl rfl, .refl rfl⟩
  | ifThenElse hv hw ha hb =>
      cases hv
      exact ⟨_, _, hw, ha, hb⟩
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv
  | resLoan hv | box hv | adt hv | cons hv | bot hv | fnPtr hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_fnPtr {n : Nat} {C : List BC.LftVarConstraint}
    {ts : List BC.Ty} {t : BC.Ty} {u : BC.Ty}
    (h : BC.Ty.LayoutEquivalent D (.fnPtr n C ts t) u) :
    ∃ ts' t', u = .fnPtr n C ts' t' := by
  cases h with
  | refl he => exact ⟨ts, t, he.symm⟩
  | fnPtr hv hw =>
      cases hv
      exact ⟨_, _, hw⟩
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv
  | resLoan hv | box hv | adt hv | cons hv | bot hv | ifThenElse hv | variants hv => cases hv

theorem BC.Ty.LayoutEquivalent.inv_variants {T : String} {τs : List BC.Ty}
    {V : List (Option (List BC.Ty))} {u : BC.Ty}
    (h : BC.Ty.LayoutEquivalent D (.variants T τs V) u) :
    ∃ τs' V', u = .variants T τs' V' ∧
      (∃ hl : τs.length = τs'.length, ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) ∧
      V.length = V'.length ∧
      (∀ n, BC.Variants.lookup V n = none ↔ BC.Variants.lookup V' n = none) ∧
      (∀ n υs υs', BC.Variants.lookup V n = some υs → BC.Variants.lookup V' n = some υs' →
        υs.length = υs'.length) ∧
      (∀ n υs υs', BC.Variants.lookup V n = some υs → BC.Variants.lookup V' n = some υs' →
        ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
          BC.Ty.LayoutEquivalent D υs[k] υs'[k]) := by
  cases h with
  | refl he =>
      refine ⟨τs, V, he.symm, ⟨rfl, fun j hj => .reflOld rfl⟩, rfl, fun _ => Iff.rfl,
        fun n υs υs' h₁ h₂ => ?_, fun n υs υs' h₁ h₂ k hk hk' => ?_⟩
      · rw [h₁] at h₂
        cases h₂
        rfl
      · rw [h₁] at h₂
        cases h₂
        exact .refl rfl
  | variants hv hw hlenτ hτ hlen hnone hlens hs =>
      cases hv
      exact ⟨_, _, hw, ⟨hlenτ, hτ⟩, hlen, hnone, hlens, hs⟩
  | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | resBorrow hv
  | resLoan hv | box hv | adt hv | cons hv | bot hv | fnPtr hv | ifThenElse hv => cases hv

/-- The lengths read off a well-formed set of variants. -/
theorem BC.Ty.WellFormed.variants_lens_m637 {Δ : BC.TyVarCtx} {T : String} {τs : List BC.Ty}
    {V : List (Option (List BC.Ty))} (h : (BC.Ty.variants T τs V).WellFormed D Δ) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ T_d.typeVars.length = τs.length ∧
      T_d.constructors.length = V.length := by
  cases h with
  | variants hv _ hT htv hcl =>
      cases hv
      exact ⟨_, hT, htv, hcl⟩
  | lit hv | var hv | tuple hv | adt hv | cons hv | box hv | mutBorrow hv | shrBorrow hv
  | mutLoan hv | shrLoan hv | resBorrow hv | resLoan hv | bot hv | symbolic hv | ifThenElse hv
  | fnPtr hv => cases hv

end

/-! ### Restoring the layout annotations of a value -/

private theorem exists_list_of_index {α : Type} {n : Nat} {P : (i : Nat) → i < n → α → Prop}
    (h : ∀ i (hi : i < n), ∃ a, P i hi a) :
    ∃ as : List α, ∃ hlen : as.length = n, ∀ i (hi : i < as.length), P i (hlen ▸ hi) as[i] := by
  refine ⟨List.ofFn (fun i : Fin n => Classical.choose (h i i.2)), List.length_ofFn, ?_⟩
  intro i hi
  simp only [List.getElem_ofFn]
  exact Classical.choose_spec (h i _)

private theorem Values.allValidLifetimes_of_get {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, (∀ i (hi : i < vs.length), vs[i].AllValidLifetimes Γ) →
      Values.AllValidLifetimes Γ vs
  | [], _ => trivial
  | v :: vs, h => ⟨h 0 (by simp), Values.allValidLifetimes_of_get fun i hi =>
      h (i + 1) (by simpa using hi)⟩

private theorem latestFuture_wf {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ_f : BC.Ty}
    {τs : List BC.Ty} (hf : τ_f.WellFormed D Δ) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (latestFuture τ_f τs).WellFormed D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]; exact hf
  · exact hs _ hm

private theorem latestFuture_snoc (τ_f b : BC.Ty) (τs : List BC.Ty) :
    latestFuture τ_f (τs ++ [b]) = b := by
  rw [latestFuture_append]
  rfl

private theorem forall_mem_snoc {P : BC.Ty → Prop} {τs : List BC.Ty} {b : BC.Ty}
    (hs : ∀ τ ∈ τs, P τ) (hb : P b) : ∀ τ ∈ τs ++ [b], P τ := by
  intro τ hτ
  rcases List.mem_append.mp hτ with h | h
  · exact hs τ h
  · rw [List.mem_singleton.mp h]
    exact hb

/-- Proof-only: every node read in `w` is read at the same path in `v`, with a layout-equivalent
    BC view (`reports/bc3-hcs-design-v17.md` R19.2: the stored types of a restored value are
    layout-equivalent to the source's). -/
def Value.PathLE (D : BC.DeclCtx) (v w : Value) : Prop :=
  ∀ P x', Read w P x' → ∃ x, Read v P x ∧ BC.Ty.LayoutEquivalent D x.toBC x'.toBC

/-- Proof-only: the children of `v` and `w` are related by `Value.PathLE`. -/
def Value.ChildLE (D : BC.DeclCtx) (v w : Value) : Prop :=
  ∀ e, Option.Rel (Value.PathLE D) (v.childAt e) (w.childAt e)

theorem Value.PathLE.refl (D : BC.DeclCtx) (v : Value) : Value.PathLE D v v :=
  fun _ x' h => ⟨x', h, .refl rfl⟩

theorem Value.ChildLE.refl (D : BC.DeclCtx) (v : Value) : Value.ChildLE D v v := fun e => by
  cases v.childAt e with
  | none => exact .none
  | some c => exact .some (Value.PathLE.refl D c)

/-- `Value.PathLE` from the views and the children. -/
theorem Value.PathLE.of_childLE {D : BC.DeclCtx} {v w : Value}
    (hr : BC.Ty.LayoutEquivalent D v.toBC w.toBC) (hc : Value.ChildLE D v w) :
    Value.PathLE D v w := by
  intro P x' h
  cases P with
  | nil =>
      obtain rfl := Read.det h (.base rfl rfl)
      exact ⟨v, .base rfl rfl, hr⟩
  | cons e P =>
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp h
      have hrel := hc e
      rw [hc'] at hrel
      cases hv : v.childAt e with
      | none =>
          rw [hv] at hrel
          cases hrel
      | some c =>
          rw [hv] at hrel
          cases hrel with
          | some hpl =>
              obtain ⟨x, hx, hle⟩ := hpl P x' hr'
              exact ⟨x, Read.cons_iff.mpr ⟨c, hv, hx⟩, hle⟩

theorem Value.PathLE.of_le {D : BC.DeclCtx} {c w : Value} {u : BC.Ty}
    (hle : BC.Ty.LayoutEquivalent D c.toBC u) (hto : w.toBC = u) (hch : Value.ChildLE D c w) :
    Value.PathLE D c w := by
  subst hto
  exact Value.PathLE.of_childLE hle hch

theorem Value.ChildLE.of_childAt_eq {D : BC.DeclCtx} {v w : Value}
    (h : ∀ e, w.childAt e = v.childAt e) : Value.ChildLE D v w := fun e => by
  rw [h e]
  exact Value.ChildLE.refl D v e

/-- Proof-only: `w` is `v` with its view restored to `u`: an LLBCα subtype of `v` at every loan
    set, of view `u`, valid, equal to `v` up to its stored BC types, which are layout-equivalent
    to `v`'s (`Value.ChildLE`). -/
def Value.Relaid (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet) (v : Value)
    (u : BC.Ty) (w : Value) : Prop :=
  (∀ Λ, Subtype D Δ Γ Α Λ v w) ∧ w.toBC = u ∧ w.AllValidLifetimes Γ ∧
    w.eraseTypes = v.eraseTypes ∧ Value.ChildLE D v w

theorem Value.Relaid.keep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {v : Value} {u : BC.Ty} (hu : u = v.toBC) (hval : v.AllValidLifetimes Γ) :
    Value.Relaid D Δ Γ Α v u v :=
  ⟨fun _ => .refl rfl, hu.symm, hval, rfl, Value.ChildLE.refl D v⟩

/-- **Restoring the layout annotations of a value.** A well-formed valid value whose view is
    layout-equivalent to `u` is related to a value of view `u` (`Value.Relaid`). -/
theorem Value.relayout {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {allowDead : Bool} :
    ∀ (v : Value) (Α : BC.LftSet) (u : BC.Ty),
      v.WellFormed D Δ Γ Α allowDead → v.AllValidLifetimes Γ →
      BC.Ty.LayoutEquivalent D v.toBC u → ∃ w, Value.Relaid D Δ Γ Α v u w := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      intro Α u hwf hval hle
      cases v with
      | lit s l =>
          refine ⟨_, Value.Relaid.keep ?_ hval⟩
          rcases s with _ | ⟨s, _ | _⟩
          · simp only [Value.toBC] at hle ⊢
            exact BC.Ty.LayoutEquivalent.inv_lit hle
          · simp only [Value.toBC] at hle ⊢
            exact BC.Ty.LayoutEquivalent.inv_lit hle
          · simp only [Value.toBC] at hle ⊢
            exact BC.Ty.LayoutEquivalent.inv_symbolic hle
      | var a x =>
          simp only [Value.toBC] at hle
          exact ⟨_, Value.Relaid.keep
            (by simpa only [Value.toBC] using BC.Ty.LayoutEquivalent.inv_var hle) hval⟩
      | tuple vs =>
          simp only [Value.toBC] at hle
          obtain ⟨us, rfl, hlen, hs⟩ := BC.Ty.LayoutEquivalent.inv_tuple hle
          have hlen' : vs.length = us.length := by simpa only [List.length_map] using hlen
          have hex : ∀ i (hi : i < vs.length), ∃ w,
              Value.Relaid D Δ Γ Α vs[i] (us[i]'(hlen' ▸ hi)) w := by
            intro i hi
            have hli := hs i (by simpa only [List.length_map] using hi)
            simp only [List.getElem_map] at hli
            have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            exact ih (sizeOf vs[i]) (by simp at hsize; omega) vs[i] rfl Α _
              (Values.WellFormed.get hwf i hi) (Values.AllValidLifetimes.get hval i hi) hli
          obtain ⟨ws, hlenw, hws⟩ := exists_list_of_index hex
          refine ⟨.tuple ws, fun Λ => .tuple rfl rfl hlenw.symm fun i hi =>
              (hws i (hlenw ▸ hi)).1 _, ?_,
            Values.allValidLifetimes_of_get fun i hi => (hws i hi).2.2.1, ?_, ?_⟩
          · simp only [Value.toBC, BC.Ty.tuple.injEq]
            apply List.ext_getElem (by simp only [List.length_map, hlenw, hlen'])
            intro i h₁ h₂
            simp only [List.getElem_map]
            exact (hws i (by simpa only [List.length_map] using h₁)).2.1
          · simp only [Value.eraseTypes, Values.eraseTypes_eq_map, Value.tuple.injEq]
            apply List.ext_getElem (by simp only [List.length_map, hlenw])
            intro i h₁ h₂
            simp only [List.getElem_map]
            exact (hws i (by simpa only [List.length_map] using h₁)).2.2.2.1
          · intro e
            cases e with
            | field i =>
                show Option.Rel _ vs[i]? ws[i]?
                by_cases hi : i < ws.length
                · have hi' : i < vs.length := hlenw ▸ hi
                  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi]
                  have hli := hs i (by simpa only [List.length_map] using hi')
                  simp only [List.getElem_map] at hli
                  exact .some (Value.PathLE.of_le hli (hws i hi).2.1 (hws i hi).2.2.2.2)
                · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                  exact .none
            | deref | loan | bot | var | cycle | ifThenElse => exact .none
      | mutLoan vis ℓ α₀ α τ_f τs =>
          obtain ⟨hα, hdead, hseq, hwff, hwfs⟩ := hwf
          have hwfL := latestFuture_wf hwff hwfs
          have hvalL := BC.Ty.ValidLifetimes.latestFuture hval.2.2.1 hval.2.2.2
          have key : ∀ b, BC.Ty.LayoutEquivalent D (latestFuture τ_f τs) b →
              Value.Relaid D Δ Γ Α (.mutLoan vis ℓ α₀ α τ_f τs)
                (Value.mutLoan vis ℓ α₀ α τ_f (τs ++ [b])).toBC
                (.mutLoan vis ℓ α₀ α τ_f (τs ++ [b])) := by
            intro b hb
            have hsub := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfL hb).2 Γ Α .regular).1
            refine ⟨fun Λ => .mutLoan rfl rfl (BC.LftLe.reflOld rfl) (List.prefix_append _ _)
              (hseq.snoc hsub) hdead, rfl, ⟨hval.1, hval.2.1, hval.2.2.1,
                forall_mem_snoc hval.2.2.2 ((hb.allValidLifetimes Γ).mp hvalL)⟩, rfl,
                Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
          cases vis with
          | true =>
              simp only [Value.toBC] at hle
              obtain ⟨b, rfl, hb⟩ := BC.Ty.LayoutEquivalent.inv_mutLoan hle
              have h := key b hb
              simp only [Value.toBC, latestFuture_snoc] at h
              exact ⟨_, h⟩
          | false =>
              simp only [Value.toBC] at hle
              have h := key u hle
              simp only [Value.toBC, latestFuture_snoc] at h
              exact ⟨_, h⟩
      | mutBorrow ℓ α₀ α τ_p_0 τ_p c =>
          obtain ⟨-, -, -, hwfc, hwfp⟩ := hwf
          simp only [Value.toBC] at hle
          obtain ⟨p', c', rfl, hp, hc⟩ := BC.Ty.LayoutEquivalent.inv_mutBorrow hle
          obtain ⟨w, hsw, hto, hvw, hew, hch⟩ :=
            ih (sizeOf c) (by simp at hsize; omega) c rfl _ c' hwfc hval.2.2.2.2 hc
          have hsub := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfp hp).2 Γ ∅ .regular).2
          exact ⟨.mutBorrow ℓ α₀ α τ_p_0 p' w,
            fun Λ => .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) hsub (hsw _),
            by simp only [Value.toBC, hto],
            ⟨hval.1, hval.2.1, hval.2.2.1, (hp.allValidLifetimes Γ).mp hval.2.2.2.1, hvw⟩,
            by simp only [Value.eraseTypes, hew],
            fun e => by
              cases e with
              | deref => exact .some (Value.PathLE.of_le hc hto hch)
              | loan | bot | var | cycle | field | ifThenElse => exact .none⟩
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
          simp only [Value.toBC] at hle
          obtain ⟨p', c', rfl, hp, hc⟩ := BC.Ty.LayoutEquivalent.inv_mutBorrow hle
          cases o with
          | none =>
              obtain ⟨-, -, hwfp, hwfc, -⟩ := hwf
              have hsp := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfp hp).2 Γ ∅ .regular).2
              have hsc := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfc hc).2 Γ ∅ .regular).1
              exact ⟨.deadMutBorrow α τ_p_0 p' τ_c_0 c' none,
                fun Λ => .deadMutBorrow rfl rfl (BC.LftLe.reflOld rfl) hsp hsc,
                by simp only [Value.toBC],
                ⟨hval.1, hval.2.1, (hp.allValidLifetimes Γ).mp hval.2.2.1, hval.2.2.2.1,
                  (hc.allValidLifetimes Γ).mp hval.2.2.2.2⟩,
                by simp only [Value.eraseTypes],
                Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
          | some x =>
              obtain ⟨-, -, hwfp, hwfc, -⟩ := hwf
              have hsp := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfp hp).2 Γ ∅ .regular).2
              have hsc := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfc hc).2 Γ ∅ .regular).1
              exact ⟨.deadMutBorrow α τ_p_0 p' τ_c_0 c' (some x),
                fun Λ => .deadMutBorrow rfl rfl (BC.LftLe.reflOld rfl) hsp hsc,
                by simp only [Value.toBC],
                ⟨hval.1, hval.2.1, (hp.allValidLifetimes Γ).mp hval.2.2.1, hval.2.2.2.1,
                  (hc.allValidLifetimes Γ).mp hval.2.2.2.2.1, hval.2.2.2.2.2⟩,
                by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          obtain ⟨hdead, -, hseq, hwff, hwfs⟩ := hwf
          have hwfL := latestFuture_wf hwff hwfs
          have hvalL := BC.Ty.ValidLifetimes.latestFuture hval.2.2.1 hval.2.2.2
          have key : ∀ b, BC.Ty.LayoutEquivalent D (latestFuture τ_f τs) b →
              Value.Relaid D Δ Γ Α (.cyclicMutLoan vis ℓ Α_c α τ_f τs)
                (Value.cyclicMutLoan vis ℓ Α_c α τ_f (τs ++ [b])).toBC
                (.cyclicMutLoan vis ℓ Α_c α τ_f (τs ++ [b])) := by
            intro b hb
            have hsub := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfL hb).2 Γ Α .regular).1
            refine ⟨fun Λ => .cyclicMutLoan rfl rfl (BC.LftLe.reflOld rfl) (List.prefix_append _ _)
              (hseq.snoc hsub) hdead, rfl, ⟨hval.1, hval.2.1, hval.2.2.1,
                forall_mem_snoc hval.2.2.2 ((hb.allValidLifetimes Γ).mp hvalL)⟩, rfl,
                Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
          cases vis with
          | true =>
              simp only [Value.toBC] at hle
              obtain ⟨b, rfl, hb⟩ := BC.Ty.LayoutEquivalent.inv_mutLoan hle
              have h := key b hb
              simp only [Value.toBC, latestFuture_snoc] at h
              exact ⟨_, h⟩
          | false =>
              simp only [Value.toBC] at hle
              have h := key u hle
              simp only [Value.toBC, latestFuture_snoc] at h
              exact ⟨_, h⟩
      | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c =>
          obtain ⟨-, -, -, -, hwfp, hwfc, -⟩ := hwf
          simp only [Value.toBC] at hle
          obtain ⟨p', c', rfl, hp, hc⟩ := BC.Ty.LayoutEquivalent.inv_mutBorrow hle
          have hsp := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfp hp).2 Γ ∅ .regular).2
          have hsc := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfc hc).2 Γ ∅ .regular).1
          exact ⟨.cyclicMutBorrow ℓ Α_c β τ_p_0 p' τ_c_0 c' c,
            fun Λ => .cyclicMutBorrow rfl rfl (BC.LftLe.reflOld rfl) hsp hsc,
            by simp only [Value.toBC],
            ⟨hval.1, hval.2.1, hval.2.2.1, (hp.allValidLifetimes Γ).mp hval.2.2.2.1,
              hval.2.2.2.2.1, (hc.allValidLifetimes Γ).mp hval.2.2.2.2.2.1, hval.2.2.2.2.2.2⟩,
            by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c =>
          obtain ⟨-, -, -, -, hwfp, hwfc, -⟩ := hwf
          simp only [Value.toBC] at hle
          obtain ⟨p', c', rfl, hp, hc⟩ := BC.Ty.LayoutEquivalent.inv_mutBorrow hle
          have hsp := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfp hp).2 Γ ∅ .regular).2
          have hsc := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfc hc).2 Γ ∅ .regular).1
          exact ⟨.pinnedMutBorrow ℓ α₀ β_c τ_p_0 p' c' c,
            fun Λ => .pinnedMutBorrow rfl rfl (BC.LftLe.reflOld rfl) hsp hsc,
            by simp only [Value.toBC],
            ⟨hval.1, hval.2.1, hval.2.2.1, (hp.allValidLifetimes Γ).mp hval.2.2.2.1,
              (hc.allValidLifetimes Γ).mp hval.2.2.2.2.1, hval.2.2.2.2.2⟩,
            by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
      | virtualMutLoan α₀ α c τ_f τs =>
          obtain ⟨-, -, hty, hseq, hforget, hwff, hwfs⟩ := hwf
          have hwfL := latestFuture_wf hwff hwfs
          have hvalL := BC.Ty.ValidLifetimes.latestFuture hval.2.2.2.1 hval.2.2.2.2
          simp only [Value.toBC] at hle
          obtain ⟨b, rfl, hb⟩ := BC.Ty.LayoutEquivalent.inv_mutLoan hle
          have hsub := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfL hb).2 Γ Α .regular).1
          exact ⟨.virtualMutLoan α₀ α c τ_f (τs ++ [b]),
            fun Λ => .virtualMutLoan rfl rfl (BC.LftLe.reflOld rfl) (List.prefix_append _ _)
              (.refl rfl) (hseq.snoc hsub) hty hforget.change_alpha_inside,
            by simp only [Value.toBC, latestFuture_snoc],
            ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1,
              forall_mem_snoc hval.2.2.2.2 ((hb.allValidLifetimes Γ).mp hvalL)⟩,
            by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
      | fakeMutLoan α c =>
          simp only [Value.toBC] at hle
          obtain ⟨b, rfl, hb⟩ := BC.Ty.LayoutEquivalent.inv_mutLoan hle
          obtain ⟨w, hsw, hto, hvw, hew, hch⟩ :=
            ih (sizeOf c) (by simp at hsize; omega) c rfl _ b hwf hval.2 hb
          exact ⟨.fakeMutLoan α w, fun Λ => .fakeMutLoan rfl rfl (BC.LftLe.reflOld rfl) (hsw _),
            by simp only [Value.toBC, hto], ⟨hval.1, hvw⟩, by simp only [Value.eraseTypes, hew],
                                                           fun e => by
                                                             cases e with
                                                             | loan => exact .some (Value.PathLE.of_le hb hto hch)
                                                             | deref | bot | var | cycle
                                                             | field | ifThenElse => exact .none⟩
      | shrLoan vis ℓ α c =>
          obtain ⟨hhide, hwfc⟩ := hwf
          have hguard : vis = false → BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ := by
            intro hv
            rcases hhide hv with ⟨-, hd⟩ | ⟨γ, hγ, hle', -⟩
            · exact .inl hd
            · exact .inr ⟨γ, hγ, hle'⟩
          cases vis with
          | true =>
              simp only [Value.toBC] at hle
              obtain ⟨b, rfl, hb⟩ := BC.Ty.LayoutEquivalent.inv_shrLoan hle
              obtain ⟨w, hsw, hto, hvw, hew, hch⟩ :=
                ih (sizeOf c) (by simp at hsize; omega) c rfl _ b hwfc hval.2 hb
              exact ⟨.shrLoan true ℓ α w,
                fun Λ => .shrLoan rfl rfl (BC.LftLe.reflOld rfl) hguard (hsw _),
                by simp only [Value.toBC, hto], ⟨hval.1, hvw⟩,
                by simp only [Value.eraseTypes, hew],
                fun e => by
                  cases e with
                  | loan => exact .some (Value.PathLE.of_le hb hto hch)
                  | deref | bot | var | cycle | field | ifThenElse => exact .none⟩
          | false =>
              simp only [Value.toBC] at hle
              obtain ⟨w, hsw, hto, hvw, hew, hch⟩ :=
                ih (sizeOf c) (by simp at hsize; omega) c rfl _ u hwfc hval.2 hle
              exact ⟨.shrLoan false ℓ α w,
                fun Λ => .shrLoan rfl rfl (BC.LftLe.reflOld rfl) hguard (hsw _),
                by simp only [Value.toBC, hto], ⟨hval.1, hvw⟩,
                by simp only [Value.eraseTypes, hew],
                fun e => by
                  cases e with
                  | loan => exact .some (Value.PathLE.of_le hle hto hch)
                  | deref | bot | var | cycle | field | ifThenElse => exact .none⟩
      | shrBorrow ℓ α₀ τ₀ α τ =>
          obtain ⟨-, -, -, hwft⟩ := hwf
          simp only [Value.toBC] at hle
          obtain ⟨b, rfl, hb⟩ := BC.Ty.LayoutEquivalent.inv_shrBorrow hle
          have hsub := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwft hb).2 Γ ∅ .shared).1
          exact ⟨.shrBorrow ℓ α₀ τ₀ α b,
            fun Λ => .shrBorrow rfl rfl (BC.LftLe.reflOld rfl) hsub,
            by simp only [Value.toBC],
            ⟨hval.1, hval.2.1, hval.2.2.1, (hb.allValidLifetimes Γ).mp hval.2.2.2⟩,
            by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
      | deadShrBorrow α τ₀ τ o =>
          simp only [Value.toBC] at hle
          obtain ⟨b, rfl, hb⟩ := BC.Ty.LayoutEquivalent.inv_shrBorrow hle
          cases o with
          | none =>
              obtain ⟨-, hwft, -⟩ := hwf
              have hsub := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwft hb).2 Γ ∅ .shared).1
              exact ⟨.deadShrBorrow α τ₀ b none,
                fun Λ => .deadShrBorrow rfl rfl (BC.LftLe.reflOld rfl) hsub,
                by simp only [Value.toBC],
                ⟨hval.1, hval.2.1, (hb.allValidLifetimes Γ).mp hval.2.2⟩,
                by simp only [Value.eraseTypes],
                Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
          | some x =>
              obtain ⟨-, hwft, -⟩ := hwf
              have hsub := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwft hb).2 Γ ∅ .shared).1
              exact ⟨.deadShrBorrow α τ₀ b (some x),
                fun Λ => .deadShrBorrow rfl rfl (BC.LftLe.reflOld rfl) hsub,
                by simp only [Value.toBC],
                ⟨hval.1, hval.2.1, (hb.allValidLifetimes Γ).mp hval.2.2.1, hval.2.2.2⟩,
                by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
      | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
          obtain ⟨-, -, -, hdead, hseq, -, -, hwfp, hwff, hwfs⟩ := hwf
          have hwfL := latestFuture_wf hwfp hwfs
          have hvalL := BC.Ty.ValidLifetimes.latestFuture hval.2.2.2.2.1
            hval.2.2.2.2.2.2.2
          have key : ∀ b f', BC.Ty.LayoutEquivalent D (latestFuture τ_p τs) b →
              BC.Ty.LayoutEquivalent D τ_f f' →
              Value.Relaid D Δ Γ Α (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
                (Value.resBorrow res ℓ α₀ α τ_p (τs ++ [b]) β₀ β τ_f_0 f').toBC
                (.resBorrow res ℓ α₀ α τ_p (τs ++ [b]) β₀ β τ_f_0 f') := by
            intro b f' hb hf
            have hsb := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfL hb).2 Γ
              (BC.LftSet.filterLe Γ (some β₀) Α) .regular).1
            have hsf := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwff hf).2 Γ ∅ .regular).2
            refine ⟨fun Λ => .resBorrow rfl rfl (BC.LftLe.reflOld rfl) (BC.LftLe.reflOld rfl)
              (List.prefix_append _ _) (hseq.snoc hsb) hsf hdead, rfl,
              ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1, hval.2.2.2.2.2.1,
                (hf.allValidLifetimes Γ).mp hval.2.2.2.2.2.2.1,
                forall_mem_snoc hval.2.2.2.2.2.2.2 ((hb.allValidLifetimes Γ).mp hvalL)⟩, rfl,
                Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
          cases res with
          | true =>
              simp only [Value.toBC] at hle
              obtain ⟨b, f', rfl, hb, hf⟩ := BC.Ty.LayoutEquivalent.inv_resBorrow hle
              have h := key b f' hb hf
              simp only [Value.toBC, latestFuture_snoc] at h
              exact ⟨_, h⟩
          | false =>
              simp only [Value.toBC] at hle
              obtain ⟨f', b, rfl, hf, hb⟩ := BC.Ty.LayoutEquivalent.inv_mutBorrow hle
              have h := key b f' hb hf
              simp only [Value.toBC, latestFuture_snoc] at h
              exact ⟨_, h⟩
      | activatedResBorrow α τ_p β τ_f c =>
          obtain ⟨hwfR, -, hty⟩ := hwf
          simp only [Value.toBC] at hle
          obtain ⟨p', f', rfl, hp, hf⟩ := BC.Ty.LayoutEquivalent.inv_resBorrow hle
          have hsR := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfR hle).2 Γ Α .regular).1
          obtain ⟨hpf, hwp, hwf', -, hβ⟩ := BC.Ty.WellFormedV.resBorrow_iff.mp hwfR.toV
          have hwfM : (BC.Ty.mutBorrow β τ_f τ_p).WellFormed D Δ.toBC :=
            (BC.Ty.WellFormedV.mutBorrow_iff.mpr ⟨hpf.symm, hwf', hwp, hβ⟩).toWF
          have hsM := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfM
            (.mutBorrow rfl rfl hf hp)).2 Γ Α .regular).1
          exact ⟨.activatedResBorrow α p' β f' c,
            fun Λ => .activatedResBorrow rfl rfl hsR (.refl rfl) (hty.trans hsM),
            by simp only [Value.toBC],
            ⟨hval.1, hval.2.1, hval.2.2.1, (hp.allValidLifetimes Γ).mp hval.2.2.2.1,
              (hf.allValidLifetimes Γ).mp hval.2.2.2.2⟩,
            by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
      | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
          obtain ⟨-, -, -, -, hseq, hwff, hwfp, hwfs⟩ := hwf
          have hwfL := latestFuture_wf hwfp hwfs
          have hvalL := BC.Ty.ValidLifetimes.latestFuture hval.2.2.2.2.2.1
            hval.2.2.2.2.2.2
          simp only [Value.toBC] at hle
          obtain ⟨f', b, rfl, hf, hb⟩ := BC.Ty.LayoutEquivalent.inv_mutBorrow hle
          have hsb := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfL hb).2 Γ
            (BC.LftSet.filterLe Γ (some β₀) Α) .regular).1
          have hsf := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwff hf).2 Γ ∅ .regular).2
          exact ⟨.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 f' τ_p (τs ++ [b]),
            fun Λ => .cyclicResBorrow rfl rfl (BC.LftLe.reflOld rfl) (List.prefix_append _ _) hsf
              (hseq.snoc hsb),
            by simp only [Value.toBC, latestFuture_snoc],
            ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, (hf.allValidLifetimes Γ).mp hval.2.2.2.2.1,
              hval.2.2.2.2.2.1, forall_mem_snoc hval.2.2.2.2.2.2 ((hb.allValidLifetimes Γ).mp hvalL)⟩,
            by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
      | resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs =>
          obtain ⟨-, -, -, hwfc, -, -, hseq, hres, hvis, hwfp, hwff, hwfs⟩ := hwf
          have hwfL := latestFuture_wf hwff hwfs
          have hvalL := BC.Ty.ValidLifetimes.latestFuture hval.2.2.2.2.2.2.1
            hval.2.2.2.2.2.2.2
          cases res with
          | true =>
              simp only [Value.toBC] at hle
              obtain ⟨p', c', b, rfl, hp, hc, hb⟩ := BC.Ty.LayoutEquivalent.inv_resLoan hle
              obtain ⟨w, hsw, hto, hvw, hew, hch⟩ :=
                ih (sizeOf c) (by simp at hsize; omega) c rfl _ c' hwfc hval.2.2.2.2.1 hc
              have hsp := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfp hp).2 Γ ∅
                .regular).2
              have hsb := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfL hb).2 Γ Α
                .regular).1
              exact ⟨.resLoan true ℓ α₀ α p' w vis β₀ β τ_f (τs ++ [b]),
                fun Λ => .resLoan rfl rfl (BC.LftLe.reflOld rfl) (BC.LftLe.reflOld rfl) hsp (hsw _)
                  (List.prefix_append _ _) (hseq.snoc hsb) (fun h => nomatch h)
                  (fun h => nomatch h) (fun h => nomatch h) hvis,
                by simp only [Value.toBC, hto, latestFuture_snoc],
                ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hvw,
                  (hp.allValidLifetimes Γ).mp hval.2.2.2.2.2.1, hval.2.2.2.2.2.2.1,
                  forall_mem_snoc hval.2.2.2.2.2.2.2 ((hb.allValidLifetimes Γ).mp hvalL)⟩,
                by simp only [Value.eraseTypes, hew],
                fun e => by
                  cases e with
                  | loan => exact .some (Value.PathLE.of_le hc hto hch)
                  | deref | bot | var | cycle | field | ifThenElse => exact .none⟩
          | false =>
              have hsp := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfp (.refl rfl)).2 Γ ∅
                .regular).1
              have key : ∀ b, BC.Ty.LayoutEquivalent D (latestFuture τ_f τs) b →
                  Value.Relaid D Δ Γ Α (.resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f τs)
                    (Value.resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f (τs ++ [b])).toBC
                    (.resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f (τs ++ [b])) := by
                intro b hb
                have hsb := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfL hb).2 Γ Α
                  .regular).1
                refine ⟨fun Λ => .resLoan rfl rfl (BC.LftLe.reflOld rfl) (BC.LftLe.reflOld rfl) hsp
                  (.refl rfl) (List.prefix_append _ _) (hseq.snoc hsb) (fun h => (hres h).1)
                  (fun h => (hres h).2.2) (fun h => (hres h).2.1) hvis, rfl,
                  ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1, hval.2.2.2.2.1,
                    hval.2.2.2.2.2.1, hval.2.2.2.2.2.2.1,
                    forall_mem_snoc hval.2.2.2.2.2.2.2 ((hb.allValidLifetimes Γ).mp hvalL)⟩,
                  rfl, Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
              cases vis with
              | true =>
                  simp only [Value.toBC] at hle
                  obtain ⟨b, rfl, hb⟩ := BC.Ty.LayoutEquivalent.inv_mutLoan hle
                  have h := key b hb
                  simp only [Value.toBC, latestFuture_snoc] at h
                  exact ⟨_, h⟩
              | false =>
                  simp only [Value.toBC] at hle
                  have h := key u hle
                  simp only [Value.toBC, latestFuture_snoc] at h
                  exact ⟨_, h⟩
      | activatedResLoan α τ_p τ_c β τ_f c =>
          obtain ⟨hdead, hwfR, -, hty⟩ := hwf
          simp only [Value.toBC] at hle
          obtain ⟨p', c', f', rfl, hp, hc, hf⟩ := BC.Ty.LayoutEquivalent.inv_resLoan hle
          have hsR := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfR hle).2 Γ Α .regular).1
          obtain ⟨-, -, -, -, hwf', -, hβ⟩ := BC.Ty.WellFormedV.resLoan_iff.mp hwfR.toV
          have hwfM : (BC.Ty.mutLoan β τ_f).WellFormed D Δ.toBC :=
            (BC.Ty.WellFormedV.mutLoan_iff.mpr ⟨hwf', hβ⟩).toWF
          have hsM := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfM
            (.mutLoan rfl rfl hf)).2 Γ Α .regular).1
          exact ⟨.activatedResLoan α p' c' β f' c,
            fun Λ => .activatedResLoan rfl rfl hsR hdead (.refl rfl) (hty.trans hsM),
            by simp only [Value.toBC],
            ⟨hval.1, hval.2.1, hval.2.2.1, (hp.allValidLifetimes Γ).mp hval.2.2.2.1,
              (hc.allValidLifetimes Γ).mp hval.2.2.2.2.1,
              (hf.allValidLifetimes Γ).mp hval.2.2.2.2.2⟩,
            by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c =>
          obtain ⟨-, hdead, hseq, -, -, hwff, hwfs⟩ := hwf
          have hwfL := latestFuture_wf hwff hwfs
          have hvalL := BC.Ty.ValidLifetimes.latestFuture hval.2.2.2.2.1 hval.2.2.2.2.2
          have key : ∀ b, BC.Ty.LayoutEquivalent D (latestFuture τ_f τs) b →
              Value.Relaid D Δ Γ Α (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c)
                (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f (τs ++ [b]) c).toBC
                (.cyclicResLoan vis ℓ Α_c β₀ β τ_f (τs ++ [b]) c) := by
            intro b hb
            have hsub := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfL hb).2 Γ Α .regular).1
            refine ⟨fun Λ => .cyclicResLoan rfl rfl (BC.LftLe.reflOld rfl) (List.prefix_append _ _)
              (hseq.snoc hsub) hdead, rfl, ⟨hval.1, hval.2.1, hval.2.2.1, hval.2.2.2.1,
                hval.2.2.2.2.1, forall_mem_snoc hval.2.2.2.2.2 ((hb.allValidLifetimes Γ).mp hvalL)⟩,
              rfl, Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
          cases vis with
          | true =>
              simp only [Value.toBC] at hle
              obtain ⟨b, rfl, hb⟩ := BC.Ty.LayoutEquivalent.inv_mutLoan hle
              have h := key b hb
              simp only [Value.toBC, latestFuture_snoc] at h
              exact ⟨_, h⟩
          | false =>
              simp only [Value.toBC] at hle
              have h := key u hle
              simp only [Value.toBC, latestFuture_snoc] at h
              exact ⟨_, h⟩
      | box c =>
          simp only [Value.toBC] at hle
          obtain ⟨b, rfl, hb⟩ := BC.Ty.LayoutEquivalent.inv_box hle
          obtain ⟨w, hsw, hto, hvw, hew, hch⟩ :=
            ih (sizeOf c) (by simp at hsize; omega) c rfl _ b hwf hval hb
          exact ⟨.box w, fun Λ => .box rfl rfl (hsw _), by simp only [Value.toBC, hto], hvw,
            by simp only [Value.eraseTypes, hew],
            fun e => by
              cases e with
              | deref => exact .some (Value.PathLE.of_le hb hto hch)
              | loan | bot | var | cycle | field | ifThenElse => exact .none⟩
      | adt T k cons αs τs vs ηs ζ φ =>
          obtain ⟨T_d, hT, hconsNone, hαlen, hτlen, hk, hconsT, hconsF, hvslen, hcompat, hhas,
            hwfs, hwfτs⟩ := hwf
          cases cons with
          | true =>
              obtain rfl := hconsNone.mp rfl
              obtain ⟨rfl, rfl, rfl⟩ := hconsT rfl
              simp only [Value.toBC] at hle
              obtain ⟨us, ws, rfl, hτ, hlen, hs⟩ := BC.Ty.LayoutEquivalent.inv_cons hle
              have hτus : ∃ hl : τs.length = us.length,
                  ∀ j (hj : j < τs.length), BC.Compat D τs[j] us[j] := by
                rcases hτ with rfl | h
                · exact ⟨rfl, fun j hj => .reflOld rfl⟩
                · exact h
              obtain ⟨hlτ, hcτ⟩ := hτus
              have hlen' : vs.length = ws.length := by simpa only [List.length_map] using hlen
              have hex : ∀ i (hi : i < vs.length), ∃ w,
                  Value.Relaid D Δ Γ Α vs[i] (ws[i]'(hlen' ▸ hi)) w := by
                intro i hi
                have hli := hs i (by simpa only [List.length_map] using hi)
                simp only [List.getElem_map] at hli
                have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
                exact ih (sizeOf vs[i]) (by simp at hsize; omega) vs[i] rfl Α _
                  (Values.WellFormed.get hwfs i hi) (Values.AllValidLifetimes.get hval.2 i hi) hli
              obtain ⟨fs, hlenf, hfs⟩ := exists_list_of_index hex
              refine ⟨.adt T k true none us fs [] none false,
                fun Λ => .adt rfl rfl hconsNone hconsNone hlτ hcτ (fun _ _ _ _ h => nomatch h)
                  (fun h => absurd rfl h) rfl rfl (fun h => absurd rfl h) hlenf.symm
                  (fun i hi => (hfs i (hlenf ▸ hi)).1 _) (fun h => nomatch h), ?_,
                ⟨hval.1, Values.allValidLifetimes_of_get fun i hi => (hfs i hi).2.2.1⟩, ?_, ?_⟩
              · simp only [Value.toBC, BC.Ty.cons.injEq, true_and]
                apply List.ext_getElem (by simp only [List.length_map, hlenf, hlen'])
                intro i h₁ h₂
                simp only [List.getElem_map]
                exact (hfs i (by simpa only [List.length_map] using h₁)).2.1
              · simp only [Value.eraseTypes, Values.eraseTypes_eq_map, Value.adt.injEq, true_and,
                  and_true]
                apply List.ext_getElem (by simp only [List.length_map, hlenf])
                intro i h₁ h₂
                simp only [List.getElem_map]
                exact (hfs i (by simpa only [List.length_map] using h₁)).2.2.2.1
              · intro e
                cases e with
                | field i =>
                    show Option.Rel _ vs[i]? fs[i]?
                    by_cases hi : i < fs.length
                    · have hi' : i < vs.length := hlenf ▸ hi
                      rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi]
                      have hli := hs i (by simpa only [List.length_map] using hi')
                      simp only [List.getElem_map] at hli
                      exact .some (Value.PathLE.of_le hli (hfs i hi).2.1 (hfs i hi).2.2.2.2)
                    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                      exact .none
                | deref | loan | bot | var | cycle | ifThenElse => exact .none
          | false =>
              obtain ⟨⟨αs', θ'⟩, rfl⟩ := Option.ne_none_iff_exists'.mp
                (fun h => Bool.false_ne_true (hconsNone.mpr h))
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
                forall_const] at hhas hvslen
              simp only [Value.toBC] at hle
              obtain ⟨ws, rfl, hlen, hs⟩ := BC.Ty.LayoutEquivalent.inv_adt hle
              have hfacts : ∀ j (hj : j < τs.length), ws[j].WellFormed D Δ.toBC := fun j hj =>
                (BC.Ty.LayoutEquivalent.restoreFacts hD (hwfτs _ (List.getElem_mem hj))
                  (hs j hj)).1
              have hwfws : ∀ τ ∈ ws, τ.WellFormed D Δ.toBC := by
                intro τ hτ
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
                exact hfacts j (hlen ▸ hj)
              have hclosed : ∀ α ∈ (↑αs' : List (Option BC.LftVar)), BC.LftVar.ClosedIn [] α := by
                intro α hα
                simp only [List.pure_def, List.bind_eq_flatMap, List.mem_flatMap, List.mem_cons,
                  List.not_mem_nil, or_false] at hα
                obtain ⟨x, -, rfl⟩ := hα
                cases x with
                | none => trivial
                | some a => trivial
              have hwfA : (BC.Ty.adt T (↑αs' : List (Option BC.LftVar)) τs).WellFormed D
                  Δ.toBC :=
                BC.Ty.WellFormed.adt_iff.mpr ⟨⟨T_d, hT, by simp [(hαlen αs' θ' rfl).1], hτlen.symm⟩,
                  hwfτs, hclosed⟩
              have hsH := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfA hle).2 Γ Α
                .regular).1
              have hfield : ∀ (τf : List BC.Ty),
                  T_d.fieldTypesExists k αs' ws (ηs.map some) = τf →
                  ∀ j (hj : j < vs.length) (hj' : j < τf.length),
                    BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α vs[j].toBC τf[j] := by
                intro τf hτf j hj hj'
                subst hτf
                have hj₀ : j < (T_d.fieldTypesExists k αs' τs (ηs.map some)).length := by
                  simpa only [BC.TypeDecl.length_fieldTypesExists] using hj'
                have hwfF := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτlen.symm hwfτs
                  j hj₀
                have hLE := BC.TypeDecl.fieldTypes_layout_args hD hT hτlen.symm hlen
                  (fun τ hτ => (hwfτs τ hτ).toV) (fun τ hτ => (hwfws τ hτ).toL) hs j hj₀
                exact BC.Subtype.trans (hhas j hj hj₀)
                  ((BC.Ty.LayoutEquivalent.restoreFacts hD hwfF hLE).2 (Γ.killOpt ζ) Α .regular).1
              refine ⟨.adt T k false (some (αs', θ')) ws vs ηs ζ φ,
                fun Λ => .adt rfl rfl hconsNone hconsNone hlen
                  (fun j hj => (hs j hj).compat (hwfτs _ (List.getElem_mem hj)) (hfacts j hj))
                  (fun a θa a' θa' ha ha' => by cases ha; cases ha'; exact ⟨rfl, hsH⟩)
                  (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h) rfl
                  (fun j hj => .refl rfl)
                  (fun _ => ⟨T_d, αs', θ', rfl, fun h => absurd h (by decide), hT,
                    (hαlen αs' θ' rfl).1, hk, (hconsF rfl).1, fieldsσ_of_fieldTypesExists hfield⟩),
                by simp only [Value.toBC], ⟨hval.1, fun τ hτ => ?_, hval.2.2.1, hval.2.2.2⟩,
                by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
              exact ((hs j (hlen ▸ hj)).allValidLifetimes Γ).mp
                (hval.2.1 _ (List.getElem_mem _))
      | bot o τ =>
          simp only [Value.toBC] at hle
          obtain ⟨b, rfl, -, hτb⟩ := BC.Ty.LayoutEquivalent.inv_bot hle
          have hcompat : BC.Compat D τ b := by
            rcases hτb with rfl | h
            · exact .reflOld rfl
            · exact h
          cases o with
          | none =>
              exact ⟨.bot none b, fun Λ => .botBotEmpty rfl rfl hcompat,
                by simp only [Value.toBC], trivial, by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
          | some c =>
              obtain ⟨hforget, hct, -, -⟩ := hwf
              exact ⟨.bot (some c) b, fun Λ => .botBotValue rfl rfl hcompat (.refl rfl) hforget
                  (BC.Compat.trans hct hcompat),
                by simp only [Value.toBC], hval, by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
      | fnPtr f τs τ_fn τ_fn_0 =>
          obtain ⟨f_d, -, -, n₀, C₀, τs_fn, τ'', -, -, hwffn, -, -, -, -, -, -, -, -,
            m, C, τs', τ', rfl⟩ := hwf
          simp only [Value.toBC] at hle
          obtain ⟨ts', t', rfl⟩ := BC.Ty.LayoutEquivalent.inv_fnPtr hle
          have hsub := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwffn hle).2 Γ ∅ .regular).1
          exact ⟨.fnPtr f τs (.fnPtr m C ts' t') τ_fn_0,
            fun Λ => .fnPtr rfl rfl rfl hsub, by simp only [Value.toBC],
            ⟨hval.1, (hle.allValidLifetimes Γ).mp hval.2.1, hval.2.2⟩,
            by simp only [Value.eraseTypes],
            Value.ChildLE.of_childAt_eq (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)⟩
      | variants T k τs vs V =>
          obtain ⟨hVk, ⟨T_d, hT, hkc, hwfV, hfl⟩, hwfs⟩ := hwf
          obtain ⟨T_d', hT', htv, hcl⟩ := BC.Ty.WellFormed.variants_lens_m637 hwfV
          obtain rfl := BC.DeclCtx.HasTypeDecl.unique hT' hT
          rw [List.length_set] at hcl
          have hkV : k < V.length := hcl ▸ hkc
          simp only [Value.toBC] at hle
          obtain ⟨τs', W, rfl, ⟨hlτ, hcτ⟩, hVW, hnone, hlens, hs⟩ :=
            BC.Ty.LayoutEquivalent.inv_variants hle
          rw [List.length_set] at hVW
          have hself : BC.Variants.lookup (V.set k (some (vs.map Value.toBC))) k =
              some (vs.map Value.toBC) := BC.Variants.lookup_set_self hkV
          obtain ⟨μs, hμ⟩ : ∃ μs, BC.Variants.lookup W k = some μs := by
            cases hW : BC.Variants.lookup W k with
            | none => exact absurd ((hnone k).mpr hW) (by rw [hself]; simp)
            | some μs => exact ⟨μs, rfl⟩
          have hlμ : vs.length = μs.length := by
            simpa only [List.length_map] using hlens k _ _ hself hμ
          have hex : ∀ i (hi : i < vs.length), ∃ w,
              Value.Relaid D Δ Γ Α vs[i] (μs[i]'(hlμ ▸ hi)) w := by
            intro i hi
            have hli := hs k _ _ hself hμ i (by simpa only [List.length_map] using hi) (hlμ ▸ hi)
            simp only [List.getElem_map] at hli
            have hlt := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            exact ih (sizeOf vs[i]) (by simp at hsize; omega) vs[i] rfl Α _
              (Values.WellFormed.get hwfs i hi) (Values.AllValidLifetimes.get hval.1 i hi) hli
          obtain ⟨fs, hlenf, hfs⟩ := exists_list_of_index hex
          have hfsμ : fs.map Value.toBC = μs := by
            apply List.ext_getElem (by simp only [List.length_map, hlenf, hlμ])
            intro i h₁ h₂
            simp only [List.getElem_map]
            exact (hfs i (by simpa only [List.length_map] using h₁)).2.1
          have hkW : k < W.length := hVW ▸ hkV
          have hWk : BC.Variants.lookup (W.set k none) k = none := BC.Variants.lookup_set_self hkW
          /- Outside `k`, the entries of `V` are those of its view, and so are `W`'s. -/
          have hVne : ∀ m, m ≠ k → BC.Variants.lookup (V.set k (some (vs.map Value.toBC))) m =
              BC.Variants.lookup V m := fun m hm => BC.Variants.lookup_set_ne hm
          have hWne : ∀ m, m ≠ k → BC.Variants.lookup (W.set k none) m =
              BC.Variants.lookup W m := fun m hm => BC.Variants.lookup_set_ne hm
          have hmk : ∀ m μs', BC.Variants.lookup (W.set k none) m = some μs' → m ≠ k := by
            intro m μs' hm hmk
            subst hmk
            rw [hWk] at hm
            cases hm
          have hwfμ : ∀ m μs₀, m ≠ k → BC.Variants.lookup V m = some μs₀ →
              ∀ l (hl : l < μs₀.length), μs₀[l].WellFormed D Δ.toBC := by
            intro m μs₀ hm hl₀ l hl
            refine (BC.Ty.WellFormed.variants_inv hwfV).2 m μs₀ ?_ l hl
            rw [BC.Variants.lookup_set_ne hm]
            exact hl₀
          refine ⟨.variants T k τs' fs (W.set k none),
            fun Λ => .variants rfl rfl hT hlτ (hlτ ▸ htv.symm) hcτ (by rw [List.length_set]; exact hVW)
              (by rw [List.length_set, ← hVW, hcl]) hWk ?_ ?_ ?_ rfl ?_ ?_ hlenf.symm
              (fun i hi => (hfs i (hlenf ▸ hi)).1 _), ?_, ⟨?_, ?_⟩, ?_, ?_⟩
          · intro m hm hm'
            by_cases hmk' : m = k
            · subst hmk'
              exact hm hVk
            · rw [hWne m hmk'] at hm'
              rw [← hVne m hmk'] at hm
              exact hm ((hnone m).mpr hm')
          · intro m μ₁ μ₂ ⟨h₁, h₂⟩
            have hm := hmk m μ₂ h₂
            rw [hWne m hm] at h₂
            exact hlens m μ₁ μ₂ (by rw [hVne m hm]; exact h₁) h₂
          · intro m μ₁ μ₂ ⟨h₁, h₂⟩ l hl hl'
            have hm := hmk m μ₂ h₂
            rw [hWne m hm] at h₂
            have hLE := hs m μ₁ μ₂ (by rw [hVne m hm]; exact h₁) h₂ l hl hl'
            exact ((BC.Ty.LayoutEquivalent.restoreFacts hD (hwfμ m μ₁ hm h₁ l hl) hLE).2 Γ Α
              .regular).1
          · intro m μ₂ ⟨h₁, h₂⟩
            have hm := hmk m μ₂ h₂
            rw [hWne m hm] at h₂
            rw [← hVne m hm] at h₁
            rw [(hnone m).mp h₁] at h₂
            cases h₂
          · intro m μ₂ ⟨h₁, h₂⟩
            have hm := hmk m μ₂ h₂
            rw [hWne m hm] at h₂
            rw [← hVne m hm] at h₁
            rw [(hnone m).mp h₁] at h₂
            cases h₂
          · simp only [Value.toBC, List.set_set, hfsμ]
            congr 1
            refine BC.Variants.ext_lookup (by rw [List.length_set]) fun m => ?_
            by_cases hm : m = k
            · subst hm
              rw [BC.Variants.lookup_set_self hkW, hμ]
            · rw [BC.Variants.lookup_set_ne hm]
          · exact Values.allValidLifetimes_of_get fun i hi => (hfs i hi).2.2.1
          · rw [BC.Ty.ValidLifetimes_variants]
            intro υs hυs υ hυ
            obtain ⟨m, hm⟩ := BC.Variants.exists_lookup_of_mem hυs
            have hmk' := hmk m υs hm
            rw [hWne m hmk'] at hm
            obtain ⟨μ₁, h₁⟩ : ∃ μ₁, BC.Variants.lookup V m = some μ₁ := by
              cases hV : BC.Variants.lookup V m with
              | none =>
                  rw [← hVne m hmk'] at hV
                  rw [(hnone m).mp hV] at hm
                  cases hm
              | some μ₁ => exact ⟨μ₁, rfl⟩
            obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hυ
            have hl₁ : l < μ₁.length := by
              rw [hlens m μ₁ υs (by rw [hVne m hmk']; exact h₁) hm]
              exact hl
            have hLE := hs m μ₁ υs (by rw [hVne m hmk']; exact h₁) hm l hl₁ hl
            exact (hLE.allValidLifetimes Γ).mp
              (BC.Ty.ValidLifetimes_variants.mp hval.2 μ₁ (BC.Variants.lookup_mem h₁) _
                (List.getElem_mem hl₁))
          · simp only [Value.eraseTypes, Values.eraseTypes_eq_map, Value.variants.injEq, true_and,
              List.map_const', List.length_set, hVW, and_true]
            apply List.ext_getElem (by simp only [List.length_map, hlenf])
            intro i h₁ h₂
            simp only [List.getElem_map]
            exact (hfs i (by simpa only [List.length_map] using h₁)).2.2.2.1
          · intro e
            cases e with
            | field i =>
                show Option.Rel _ vs[i]? fs[i]?
                by_cases hi : i < fs.length
                · have hi' : i < vs.length := hlenf ▸ hi
                  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi]
                  have hli := hs k _ _ hself hμ i (by simpa only [List.length_map] using hi')
                    (hlμ ▸ hi')
                  simp only [List.getElem_map] at hli
                  exact .some (Value.PathLE.of_le hli ((hfs i hi).2.1.trans (by
                    simp only [← hfsμ, List.getElem_map])) (hfs i hi).2.2.2.2)
                · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
                  exact .none
            | deref | loan | bot | var | cycle | ifThenElse => exact .none
      | ifThenElse s b c τ_i_0 τ =>
          obtain ⟨hwfc, hwft, -⟩ := hwf
          cases b with
          | true =>
              simp only [Value.toBC] at hle
              obtain ⟨x, y, rfl, hx, hy⟩ := BC.Ty.LayoutEquivalent.inv_ifThenElse hle
              obtain ⟨w, hsw, hto, hvw, hew, hch⟩ :=
                ih (sizeOf c) (by simp at hsize; omega) c rfl _ x hwfc hval.1 hx
              have hsub := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwft hy).2 Γ Α
                .regular).1
              exact ⟨.ifThenElse s true w τ_i_0 y, fun Λ => .ifThenElse rfl rfl (hsw _) hsub,
                by simp only [Value.toBC, hto, if_true],
                ⟨hvw, hval.2.1, (hy.allValidLifetimes Γ).mp hval.2.2⟩,
                by simp only [Value.eraseTypes, hew],
                fun e => by
                  cases e with
                  | ifThenElse => exact .some (Value.PathLE.of_le hx hto hch)
                  | deref | loan | bot | var | cycle | field => exact .none⟩
          | false =>
              simp only [Value.toBC] at hle
              obtain ⟨x, y, rfl, hx, hy⟩ := BC.Ty.LayoutEquivalent.inv_ifThenElse hle
              obtain ⟨w, hsw, hto, hvw, hew, hch⟩ :=
                ih (sizeOf c) (by simp at hsize; omega) c rfl _ y hwfc hval.1 hy
              have hsub := ((BC.Ty.LayoutEquivalent.restoreFacts hD hwft hx).2 Γ Α
                .regular).1
              exact ⟨.ifThenElse s false w τ_i_0 x, fun Λ => .ifThenElse rfl rfl (hsw _) hsub,
                by simp only [Value.toBC, hto]; rfl,
                ⟨hvw, hval.2.1, (hx.allValidLifetimes Γ).mp hval.2.2⟩,
                by simp only [Value.eraseTypes, hew],
                fun e => by
                  cases e with
                  | ifThenElse => exact .some (Value.PathLE.of_le hy hto hch)
                  | deref | loan | bot | var | cycle | field => exact .none⟩

/-! ### Inverting the erasure, one constructor at a time

Each lemma reads a value off an erasure of a given shape: the erasure keeps the constructor and
every component that is not a stored BC type. -/

theorem Value.eraseTypes_eq_ifThenElse_m227A {v c : Value} {s : SymbolicId} {b : Bool}
    {τ_i_0 τ : BC.Ty} (h : v.eraseTypes = .ifThenElse s b c τ_i_0 τ) :
    ∃ c' τ_i_0' τ', v = .ifThenElse s b c' τ_i_0' τ' ∧ c'.eraseTypes = c := by
  cases v with
  | ifThenElse s' b' c' τ_i_0' τ' =>
      simp only [Value.eraseTypes, Value.ifThenElse.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -⟩ := h
      exact ⟨c', τ_i_0', τ', rfl, rfl⟩
  | lit | var | tuple | variants | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_mutBorrow_m227A {v c : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {p₀ p : BC.Ty} (h : v.eraseTypes = .mutBorrow ℓ α₀ α p₀ p c) :
    ∃ p₀' p' c', v = .mutBorrow ℓ α₀ α p₀' p' c' ∧ c'.eraseTypes = c := by
  cases v with
  | mutBorrow ℓ' α₀' α' p₀' p' c' =>
      simp only [Value.eraseTypes, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -, rfl⟩ := h
      exact ⟨p₀', p', c', rfl, rfl⟩
  | lit | var | tuple | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_virtualMutLoan_m227A {v c : Value} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} (h : v.eraseTypes = .virtualMutLoan α₀ α c τ_f τs) :
    ∃ c' τ_f' τs', v = .virtualMutLoan α₀ α c' τ_f' τs' ∧ c'.eraseTypes = c := by
  cases v with
  | virtualMutLoan α₀' α' c' τ_f' τs' =>
      simp only [Value.eraseTypes, Value.virtualMutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -⟩ := h
      exact ⟨c', τ_f', τs', rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_fakeMutLoan_m227A {v c : Value} {α : Option Lifetime}
    (h : v.eraseTypes = .fakeMutLoan α c) :
    ∃ c', v = .fakeMutLoan α c' ∧ c'.eraseTypes = c := by
  cases v with
  | fakeMutLoan α' c' =>
      simp only [Value.eraseTypes, Value.fakeMutLoan.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨c', rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_shrLoan_m227A {v c : Value} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} (h : v.eraseTypes = .shrLoan vis ℓ α c) :
    ∃ c', v = .shrLoan vis ℓ α c' ∧ c'.eraseTypes = c := by
  cases v with
  | shrLoan vis' ℓ' α' c' =>
      simp only [Value.eraseTypes, Value.shrLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨c', rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_resLoan_m227A {v c : Value} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {p τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.eraseTypes = .resLoan res ℓ α₀ α p c vis β₀ β τ_f τs) :
    ∃ p' c' τ_f' τs', v = .resLoan res ℓ α₀ α p' c' vis β₀ β τ_f' τs' ∧ c'.eraseTypes = c := by
  cases v with
  | resLoan res' ℓ' α₀' α' p' c' vis' β₀' β' τ_f' τs' =>
      simp only [Value.eraseTypes, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, -, -⟩ := h
      exact ⟨p', c', τ_f', τs', rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_activatedResLoan_m227A {v c : Value} {α β : Option Lifetime}
    {p τ τ_f : BC.Ty} (h : v.eraseTypes = .activatedResLoan α p τ β τ_f c) :
    ∃ p' τ' τ_f', v = .activatedResLoan α p' τ' β τ_f' c := by
  cases v with
  | activatedResLoan α' p' τ' β' τ_f' c' =>
      simp only [Value.eraseTypes, Value.activatedResLoan.injEq] at h
      obtain ⟨rfl, -, -, rfl, -, rfl⟩ := h
      exact ⟨p', τ', τ_f', rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_activatedResBorrow_m227A {v c : Value} {α β : Option Lifetime}
    {p τ_f : BC.Ty} (h : v.eraseTypes = .activatedResBorrow α p β τ_f c) :
    ∃ p' τ_f', v = .activatedResBorrow α p' β τ_f' c := by
  cases v with
  | activatedResBorrow α' p' β' τ_f' c' =>
      simp only [Value.eraseTypes, Value.activatedResBorrow.injEq] at h
      obtain ⟨rfl, -, rfl, -, rfl⟩ := h
      exact ⟨p', τ_f', rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_box_m227A {v c : Value} (h : v.eraseTypes = .box c) :
    ∃ c', v = .box c' ∧ c'.eraseTypes = c := by
  cases v with
  | box c' =>
      simp only [Value.eraseTypes, Value.box.injEq] at h
      exact ⟨c', rfl, h⟩
  | lit | var | tuple | variants | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | fnPtr | ifThenElse =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_tuple_m227A {v : Value} {ws : List Value}
    (h : v.eraseTypes = .tuple ws) : ∃ vs, v = .tuple vs ∧ Values.eraseTypes vs = ws := by
  cases v with
  | tuple vs =>
      simp only [Value.eraseTypes, Value.tuple.injEq] at h
      exact ⟨vs, rfl, h⟩
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_deadMutBorrow_m227A {v c : Value} {α : Option Lifetime}
    {p₀ c₀ p q : BC.Ty} (h : v.eraseTypes = .deadMutBorrow α p₀ c₀ p q (some c)) :
    ∃ p₀' c₀' p' q' c', v = .deadMutBorrow α p₀' c₀' p' q' (some c') ∧ c'.eraseTypes = c := by
  cases v with
  | deadMutBorrow α' p₀' c₀' p' q' o =>
      cases o with
      | none => simp [Value.eraseTypes] at h
      | some c' =>
          simp only [Value.eraseTypes, Value.deadMutBorrow.injEq, Option.some.injEq] at h
          obtain ⟨rfl, -, -, -, -, rfl⟩ := h
          exact ⟨p₀', c₀', p', q', c', rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_deadShrBorrow_m227A {v c : Value} {α : Option Lifetime}
    {τ₀ τ : BC.Ty} (h : v.eraseTypes = .deadShrBorrow α τ₀ τ (some c)) :
    ∃ τ₀' τ' c', v = .deadShrBorrow α τ₀' τ' (some c') ∧ c'.eraseTypes = c := by
  cases v with
  | deadShrBorrow α' τ₀' τ' o =>
      cases o with
      | none => simp [Value.eraseTypes] at h
      | some c' =>
          simp only [Value.eraseTypes, Value.deadShrBorrow.injEq, Option.some.injEq] at h
          obtain ⟨rfl, -, -, rfl⟩ := h
          exact ⟨τ₀', τ', c', rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_botSome_m227A {v c : Value} {τ : BC.Ty}
    (h : v.eraseTypes = .bot (some c) τ) :
    ∃ τ' c', v = .bot (some c') τ' ∧ c'.eraseTypes = c := by
  cases v with
  | bot o τ' =>
      cases o with
      | none => simp [Value.eraseTypes] at h
      | some c' =>
          simp only [Value.eraseTypes, Value.bot.injEq, Option.some.injEq] at h
          exact ⟨τ', c', rfl, h.1⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_adt_m227A {v : Value} {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty} {ws : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (h : v.eraseTypes = .adt T n cons αs τs ws ηs ζ φ) :
    ∃ τs' vs, v = .adt T n cons αs τs' vs ηs ζ φ ∧
      (cons = true → Values.eraseTypes vs = ws) ∧ (cons = false → vs = ws) := by
  cases v with
  | adt T' n' cons' αs' τs' vs ηs' ζ' φ' =>
      cases cons' with
      | false =>
          simp only [Value.eraseTypes, Value.adt.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨τs', vs, rfl, fun h => Bool.noConfusion h, fun _ => rfl⟩
      | true =>
          simp only [Value.eraseTypes, Value.adt.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨τs', vs, rfl, fun _ => rfl, fun h => Bool.noConfusion h⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h

/-- A value whose erasure is a set of variants is a set of variants with the same tag and
    constructor, whose fields erase to the erased fields. -/
theorem Value.eraseTypes_eq_variants_m637A {v : Value} {T : String} {n : Nat} {τs : List BC.Ty}
    {ws : List Value} {V : List (Option (List BC.Ty))}
    (h : v.eraseTypes = .variants T n τs ws V) :
    ∃ τs' vs V', v = .variants T n τs' vs V' ∧ Values.eraseTypes vs = ws := by
  cases v with
  | variants T' n' τs' vs V' =>
      simp only [Value.eraseTypes, Value.variants.injEq] at h
      obtain ⟨rfl, rfl, -, rfl, -⟩ := h
      exact ⟨τs', vs, V', rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

/-- Two lists with the same erasure have pointwise the same erasures. -/
theorem Values.eraseTypes_get_m227A {ws vs : List Value}
    (he : Values.eraseTypes ws = Values.eraseTypes vs) :
    ∃ hlen : ws.length = vs.length, ∀ i (hi : i < ws.length),
      ws[i].eraseTypes = vs[i].eraseTypes := by
  rw [Values.eraseTypes_eq_map, Values.eraseTypes_eq_map] at he
  have hlen : ws.length = vs.length := by simpa using congrArg List.length he
  refine ⟨hlen, fun i hi => ?_⟩
  have hi' : i < vs.length := hlen ▸ hi
  have := congrArg (fun l => l[i]?) he
  simpa [hi, hi'] using this

private theorem Values.wellFormed_of_get_m227A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} :
    ∀ {vs : List Value}, (∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ Α ad) →
      Values.WellFormed D Δ Γ Α vs ad
  | [], _ => trivial
  | v :: vs, h =>
      ⟨h 0 (by simp), Values.wellFormed_of_get_m227A fun i hi => h (i + 1) (by simpa using hi)⟩

/-- **A permissively well-formed valid value with the erasure of a strictly well-formed one is
    strictly well formed** (same context, same set of enclosing shared-loan lifetimes). The only
    clause of `Value.WellFormed` that validity does not strengthen by itself is the hidden shared
    loan with no lifetime; it is read off the source, which has the same node under the same
    enclosing loans (investigator m225I, ported by m227A). -/
theorem Value.WellFormed.strict_of_eraseTypes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) :
    ∀ (w v : Value) (Α : BC.LftSet), w.WellFormed D Δ Γ Α true → w.AllValidLifetimes Γ →
      w.StrictIslands D Δ Γ → v.WellFormed D Δ Γ Α false → w.eraseTypes = v.eraseTypes →
      w.WellFormed D Δ Γ Α false := by
  intro w
  induction hsize : sizeOf w using Nat.strong_induction_on generalizing w with
  | h n ih =>
      intro v Α hw hl hi hv he
      cases w with
      | lit | var | mutLoan | cyclicMutBorrow | pinnedMutBorrow | shrBorrow | resBorrow =>
          exact hw
      | cyclicMutLoan =>
          exact ⟨hw.1, CyclicCover.of_live hw.2.1 hl.2.1, hw.2.2⟩
      | cyclicResBorrow =>
          exact ⟨hw.1, CyclicCover.of_live hw.2.1 hl.2.2.1, hw.2.2⟩
      | fnPtr f τs τ_fn τ_fn_0 =>
          exact Value.WellFormed.fnPtr_toStrict hD hw hl
      | cyclicResLoan =>
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hi, hw.2.2.2.2⟩
      | ifThenElse s b c τ_i_0 τ =>
          simp only [Value.eraseTypes] at he
          obtain ⟨c', _, _, rfl, hc⟩ := Value.eraseTypes_eq_ifThenElse_m227A he.symm
          exact ⟨ih (sizeOf c) (by simp at hsize; omega) c rfl c' Α hw.1 hl.1 hi hv.1 hc.symm,
            hw.2⟩
      | mutBorrow ℓ α₀ α p₀ p c =>
          simp only [Value.eraseTypes] at he
          obtain ⟨_, _, c', rfl, hc⟩ := Value.eraseTypes_eq_mutBorrow_m227A he.symm
          exact ⟨hw.1, hw.2.1, hw.2.2.1,
            ih (sizeOf c) (by simp at hsize; omega) c rfl c' _ hw.2.2.2.1 hl.2.2.2.2 hi
              hv.2.2.2.1 hc.symm, hw.2.2.2.2⟩
      | virtualMutLoan α₀ α c f ts =>
          simp only [Value.eraseTypes] at he
          obtain ⟨c', _, _, rfl, hc⟩ := Value.eraseTypes_eq_virtualMutLoan_m227A he.symm
          exact ⟨ih (sizeOf c) (by simp at hsize; omega) c rfl c' Α hw.1 hl.2.2.1 hi hv.1
            hc.symm, hw.2⟩
      | fakeMutLoan α c =>
          simp only [Value.eraseTypes] at he
          obtain ⟨c', rfl, hc⟩ := Value.eraseTypes_eq_fakeMutLoan_m227A he.symm
          exact ih (sizeOf c) (by simp at hsize; omega) c rfl c' Α hw hl.2 hi hv hc.symm
      | shrLoan vis ℓ α c =>
          simp only [Value.eraseTypes] at he
          obtain ⟨c', rfl, hc⟩ := Value.eraseTypes_eq_shrLoan_m227A he.symm
          refine ⟨fun hvis => ?_, ih (sizeOf c) (by simp at hsize; omega) c rfl c' _ hw.2 hl.2
            hi hv.2 hc.symm⟩
          rcases hv.1 hvis with hd | hb
          · exact absurd hd.1 (by simp)
          · exact .inr hb
      | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
          simp only [Value.eraseTypes] at he
          obtain ⟨_, c', _, _, rfl, hc⟩ := Value.eraseTypes_eq_resLoan_m227A he.symm
          exact ⟨hw.1, hw.2.1, hw.2.2.1,
            ih (sizeOf c) (by simp at hsize; omega) c rfl c' _ hw.2.2.2.1 hl.2.2.2.2.1 hi
              hv.2.2.2.1 hc.symm, hw.2.2.2.2⟩
      | activatedResLoan α p c β f l =>
          simp only [Value.eraseTypes] at he
          obtain ⟨_, _, _, rfl⟩ := Value.eraseTypes_eq_activatedResLoan_m227A he.symm
          exact ⟨hw.1, hw.2.1, hv.2.2.1, hw.2.2.2⟩
      | activatedResBorrow α p β f b =>
          simp only [Value.eraseTypes] at he
          obtain ⟨_, _, rfl⟩ := Value.eraseTypes_eq_activatedResBorrow_m227A he.symm
          exact ⟨hw.1, hv.2.1, hw.2.2⟩
      | box c =>
          simp only [Value.eraseTypes] at he
          obtain ⟨c', rfl, hc⟩ := Value.eraseTypes_eq_box_m227A he.symm
          exact ih (sizeOf c) (by simp at hsize; omega) c rfl c' Α hw hl hi hv hc.symm
      | deadMutBorrow α p₀ p c₀ c ov =>
          cases ov with
          | none => exact hw
          | some x =>
              simp only [Value.eraseTypes] at he
              obtain ⟨_, _, _, _, x', rfl, hx⟩ := Value.eraseTypes_eq_deadMutBorrow_m227A he.symm
              obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct, hwv⟩ := hw
              exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct,
                ih (sizeOf x) (by simp at hsize; omega) x rfl x' Α hwv hl.2.2.2.2.2 hi
                  hv.2.2.2.2.2.2.2.2.2 hx.symm⟩
      | deadShrBorrow α τ₀ τ ov =>
          cases ov with
          | none => exact hw
          | some x =>
              simp only [Value.eraseTypes] at he
              obtain ⟨_, _, x', rfl, hx⟩ := Value.eraseTypes_eq_deadShrBorrow_m227A he.symm
              obtain ⟨h₁, h₂, h₃, h₄, hf, hct, hwv⟩ := hw
              exact ⟨h₁, h₂, h₃, h₄, hf, hct,
                ih (sizeOf x) (by simp at hsize; omega) x rfl x' Α hwv hl.2.2.2 hi
                  hv.2.2.2.2.2.2 hx.symm⟩
      | bot ov τ =>
          cases ov with
          | none => exact hw
          | some x =>
              simp only [Value.eraseTypes] at he
              obtain ⟨_, x', rfl, hx⟩ := Value.eraseTypes_eq_botSome_m227A he.symm
              exact ⟨hw.1, hw.2.1,
                ih (sizeOf x) (by simp at hsize; omega) x rfl x' Α hw.2.2.1 hl hi
                  hv.2.2.1 hx.symm, hw.2.2.2⟩
      | tuple ws =>
          simp only [Value.eraseTypes] at he
          obtain ⟨vs, rfl, hvs⟩ := Value.eraseTypes_eq_tuple_m227A he.symm
          obtain ⟨hlen, hei⟩ := Values.eraseTypes_get_m227A hvs.symm
          refine Values.wellFormed_of_get_m227A fun i hi' => ?_
          have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi')
          exact ih (sizeOf ws[i]) (by simp at hsize; omega) ws[i] rfl vs[i] Α
            (Values.WellFormed.get hw i hi') (Values.AllValidLifetimes.get hl i hi')
            (Values.StrictIslands.get hi i hi') (Values.WellFormed.get hv i (hlen ▸ hi'))
            (hei i hi')
      | variants T k ts ws V =>
          obtain ⟨hVn, hdecl, hws⟩ := hw
          refine ⟨hVn, hdecl, ?_⟩
          simp only [Value.eraseTypes] at he
          obtain ⟨_, vs, _, rfl, hvs⟩ := Value.eraseTypes_eq_variants_m637A he.symm
          obtain ⟨hlen, hei⟩ := Values.eraseTypes_get_m227A hvs.symm
          obtain ⟨-, -, hvs'⟩ := hv
          refine Values.wellFormed_of_get_m227A fun i hi' => ?_
          have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi')
          exact ih (sizeOf ws[i]) (by simp at hsize; omega) ws[i] rfl vs[i] Α
            (Values.WellFormed.get hws i hi') (Values.AllValidLifetimes.get hl.1 i hi')
            (Values.StrictIslands.get hi i hi') (Values.WellFormed.get hvs' i (hlen ▸ hi'))
            (hei i hi')
      | adt T tag cons αs ts ws ηs ζ φ =>
          obtain ⟨Td, hd, hshape, hα, ht, htag, hc, hnc, hlen, hcompat, htyped, hvs, hargs⟩ := hw
          refine ⟨Td, hd, hshape, hα, ht, htag, hc, hnc, hlen, hcompat, htyped, ?_, hargs⟩
          have hlf : Values.AllValidLifetimes Γ ws := by
            cases αs with
            | none => exact hl.2
            | some as => exact hl.2.2.2.2
          cases cons with
          | false =>
              simp only [Value.eraseTypes] at he
              obtain ⟨_, vs, rfl, -, hvs'⟩ := Value.eraseTypes_eq_adt_m227A he.symm
              obtain rfl := hvs' rfl
              obtain ⟨Td', -, -, -, -, -, -, -, -, -, -, hvs', -⟩ := hv
              exact hvs'
          | true =>
              simp only [Value.eraseTypes] at he
              obtain ⟨_, vs, rfl, hvs', -⟩ := Value.eraseTypes_eq_adt_m227A he.symm
              obtain ⟨hlen', hei⟩ := Values.eraseTypes_get_m227A (hvs' rfl).symm
              obtain ⟨Td', -, -, -, -, -, -, -, -, -, -, hvs', -⟩ := hv
              refine Values.wellFormed_of_get_m227A fun i hi' => ?_
              have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi')
              exact ih (sizeOf ws[i]) (by simp at hsize; omega) ws[i] rfl vs[i] Α
                (Values.WellFormed.get hvs i hi') (Values.AllValidLifetimes.get hlf i hi')
                (Values.StrictIslands.get hi i hi') (Values.WellFormed.get hvs' i (hlen' ▸ hi'))
                (hei i hi')

/-- **`Value.relayout` keeps strict well-formedness**: the relaid value, which has the erasure of
    the source, is strictly well formed when the source is (m225I, ported by m227A). -/
theorem Value.relayout_strict {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {u : BC.Ty}
    (hwf : v.WellFormed D Δ Γ Α) (hval : v.AllValidLifetimes Γ)
    (hle : BC.Ty.LayoutEquivalent D v.toBC u) (hHL : v.HiddenLive Γ) :
    ∃ w, Value.Relaid D Δ Γ Α v u w ∧ w.WellFormed D Δ Γ Α false := by
  obtain ⟨w, hs, hto, hvw, hew, hch⟩ := Value.relayout hD v Α u hwf hval hle
  have hwP : w.WellFormed D Δ Γ Α true := Value.WellFormed.subtype hD hwf (hs ∅) hHL
  exact ⟨w, ⟨hs, hto, hvw, hew, hch⟩,
    Value.WellFormed.strict_of_eraseTypes hD w v Α hwP hvw
      ((hs ∅).strictIslands hwf.strictIslands) hwf hew⟩

/-- **A value retargeted to a layout-equivalent view.** Everything a binding retargeting asks of
    its target, in the strict mode, together with the facts the retargeting keeps: initial
    lifetimes, hidden list, anchors and `var` payloads. The target is the relaid value itself
    (`Value.relayout_strict`), not its strict view: no hidden shared loan is removed (m227A). -/
theorem Value.restoreLayout {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Ω : Env} {v : Value} {u : BC.Ty}
    (hwf : v.WellFormed D Δ Γ Α) (hval : v.AllValidLifetimes Γ)
    (hmb : v.MutBorrowLinked D Δ Γ Ω) (hsb : v.SharedBorrowLinked D Δ Γ Ω)
    (hle : BC.Ty.LayoutEquivalent D v.toBC u) (hHL : v.HiddenLive Γ) :
    ∃ t, (∀ Λ, Subtype D Δ Γ Α Λ v t) ∧ t.toBC = u ∧ t.AllValidLifetimes Γ ∧
      t.WellFormed D Δ Γ Α ∧ t.MutLoanLinked D Δ Γ ∧ t.MutBorrowLinked D Δ Γ Ω ∧
      t.SharedBorrowLinked D Δ Γ Ω ∧ t.initLfts = v.initLfts ∧ t.hidden = v.hidden ∧
      (v.AnchorsHidden → t.AnchorsHidden) ∧
      (∀ {P name x}, Read t P (.var name x) → ∃ P', Read v P' (.var name x)) ∧
      ∃ w : Value, w.eraseTypes = v.eraseTypes ∧ t = w ∧ Value.PathLE D v w := by
  obtain ⟨w, ⟨hs, hto, hvw, hew, hch⟩, hstrict⟩ := Value.relayout_strict hD hwf hval hle hHL
  obtain ⟨hmb', hsb'⟩ := (hs ∅).linked hmb hsb
  refine ⟨w, hs, hto, hvw, hstrict, hstrict.mutLoanLinked, hmb', hsb', ?_, ?_, fun ha => ?_,
    fun hr => Read.var_of_eraseTypes hew hr, w, hew, rfl, Value.PathLE.of_le hle hto hch⟩
  · rw [← Value.initLfts_eraseTypes w, hew, Value.initLfts_eraseTypes]
  · rw [← Value.hidden_eraseTypes w, hew, Value.hidden_eraseTypes]
  · rw [← Value.anchorsHidden_eraseTypes, hew, Value.anchorsHidden_eraseTypes]
    exact ha

end BorrowCheck.LLBCA

end

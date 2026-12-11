module

public import BorrowCheck.LLBCA.Proofs.Typing.MbOrigin
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreValue

/-!
# Fold fields across an erasure of the stored types

Two values with the same erasure (`Value.eraseTypes`) have the same paths, and at each path
either the same value (inside a typed container, whose contents the erasure keeps) or values with
the same erasure. A folded value keeps its fields under the erasure, so two values with the same
erasure keep each other's fold fields (`Value.FoldFieldsKeptV.of_eraseTypes`): the `hder` input of
`RetargetedBindings.residualKillStepsOn` for LayoutRestore's `KeptBinding`
(`reports/bc3-hcs-design-v17.md` R24.2, (iii-b)).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Values related by the erasure of their stored types: equal, or with the same erasure. -/
def Value.EraseRel (c c' : Value) : Prop := c = c' ∨ c.eraseTypes = c'.eraseTypes

theorem Value.EraseRel.symm {c c' : Value} (h : c.EraseRel c') : c'.EraseRel c := by
  rcases h with h | h
  · exact .inl h.symm
  · exact .inr h.symm

/-- The values with the erasure of a folded value are folded values with the same fields. -/
theorem Value.eq_adt_of_eraseTypes {u : Value} {T : String} {n : Nat} {αs : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : u.eraseTypes = (Value.adt T n false αs τs υs ηs ζ φ).eraseTypes) :
    ∃ τs₀, u = .adt T n false αs τs₀ υs ηs ζ φ := by
  cases u with
  | adt T₀ n₀ cons αs₀ τs₀ υs₀ ηs₀ ζ₀ φ₀ =>
      cases cons with
      | true => simp [Value.eraseTypes] at h
      | false =>
          simp only [Value.eraseTypes, Value.adt.injEq] at h
          obtain ⟨rfl, rfl, -, rfl, -, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨τs₀, rfl⟩
  | bot o =>
      cases o with
      | none => simp [Value.eraseTypes] at h
      | some => simp [Value.eraseTypes] at h
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.eraseTypes] at h
      | some => simp [Value.eraseTypes] at h
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.eraseTypes] at h
      | some => simp [Value.eraseTypes] at h
  | _ => simp [Value.eraseTypes] at h

/-- The fields of two lists with the same erasure are related by the erasure. -/
theorem Values.getElem?_of_eraseTypes {vs ws : List Value}
    (h : Values.eraseTypes vs = Values.eraseTypes ws) {i : Nat} {c' : Value}
    (hc : ws[i]? = some c') : ∃ c, vs[i]? = some c ∧ c.EraseRel c' := by
  rw [Values.eraseTypes_eq_map, Values.eraseTypes_eq_map] at h
  have hlen : vs.length = ws.length := by simpa using congrArg List.length h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
  have hi' : i < vs.length := hlen ▸ hi
  refine ⟨vs[i], List.getElem?_eq_getElem hi', .inr ?_⟩
  have := congrArg (fun l => l[i]?) h
  simpa [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi] using this

/-- The head constructor of a value, which the erasure of the stored types keeps. -/
def Value.eraseTag : Value → Nat
  | .lit .. => 0 | .var .. => 1 | .tuple .. => 2 | .mutLoan .. => 3 | .mutBorrow .. => 4
  | .deadMutBorrow .. => 5 | .cyclicMutLoan .. => 6 | .cyclicMutBorrow .. => 7
  | .pinnedMutBorrow .. => 8 | .virtualMutLoan .. => 9 | .fakeMutLoan .. => 10
  | .shrLoan .. => 11 | .shrBorrow .. => 12 | .deadShrBorrow .. => 13 | .resBorrow .. => 14
  | .activatedResBorrow .. => 15 | .cyclicResBorrow .. => 16 | .resLoan .. => 17
  | .activatedResLoan .. => 18 | .cyclicResLoan .. => 19 | .box .. => 20 | .adt .. => 21
  | .bot .. => 22 | .fnPtr .. => 23 | .ifThenElse .. => 24 | .variants .. => 25

theorem Value.eraseTag_eraseTypes (x : Value) : x.eraseTypes.eraseTag = x.eraseTag := by
  cases x with
  | adt _ _ cons =>
      cases cons with
      | true => rfl
      | false => rfl
  | bot o =>
      cases o with
      | none => rfl
      | some => rfl
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => rfl
      | some => rfl
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => rfl
      | some => rfl
  | _ => rfl

/-- **The children of two values with the same erasure** are related by the erasure. -/
theorem Value.childAt_of_eraseTypes {v w : Value} (h : v.eraseTypes = w.eraseTypes)
    {e : PathElem} {c' : Value} (hc : w.childAt e = some c') :
    ∃ c, v.childAt e = some c ∧ c.EraseRel c' := by
  have ht : v.eraseTag = w.eraseTag := by
    rw [← v.eraseTag_eraseTypes, h, w.eraseTag_eraseTypes]
  cases e with
  | var =>
      cases w with
      | var x u =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | var y u₀ =>
              refine ⟨u₀, rfl, .inl ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .var) h
          | _ => simp [Value.eraseTag] at ht
      | _ => simp [Value.childAt] at hc
  | deref =>
      cases w with
      | box c₁ =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | box c₀ =>
              refine ⟨c₀, rfl, .inr ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .deref) h
          | _ => simp [Value.eraseTag] at ht
      | mutBorrow _ _ _ _ _ c₁ =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | mutBorrow _ _ _ _ _ c₀ =>
              refine ⟨c₀, rfl, .inr ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .deref) h
          | _ => simp [Value.eraseTag] at ht
      | pinnedMutBorrow _ _ _ _ _ _ c₁ =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | pinnedMutBorrow _ _ _ _ _ _ c₀ =>
              refine ⟨c₀, rfl, .inl ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .deref) h
          | _ => simp [Value.eraseTag] at ht
      | _ => simp [Value.childAt] at hc
  | cycle =>
      cases w with
      | cyclicMutBorrow _ _ _ _ _ _ _ c₁ =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | cyclicMutBorrow _ _ _ _ _ _ _ c₀ =>
              refine ⟨c₀, rfl, .inl ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .cycle) h
          | _ => simp [Value.eraseTag] at ht
      | _ => simp [Value.childAt] at hc
  | loan =>
      cases w with
      | virtualMutLoan _ _ c₁ =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | virtualMutLoan _ _ c₀ =>
              refine ⟨c₀, rfl, .inr ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .loan) h
          | _ => simp [Value.eraseTag] at ht
      | fakeMutLoan _ c₁ =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | fakeMutLoan _ c₀ =>
              refine ⟨c₀, rfl, .inr ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .loan) h
          | _ => simp [Value.eraseTag] at ht
      | resLoan _ _ _ _ _ c₁ =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | resLoan _ _ _ _ _ c₀ =>
              refine ⟨c₀, rfl, .inr ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .loan) h
          | _ => simp [Value.eraseTag] at ht
      | activatedResLoan _ _ _ _ _ c₁ =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | activatedResLoan _ _ _ _ _ c₀ =>
              refine ⟨c₀, rfl, .inl ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .loan) h
          | _ => simp [Value.eraseTag] at ht
      | activatedResBorrow _ _ _ _ c₁ =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | activatedResBorrow _ _ _ _ c₀ =>
              refine ⟨c₀, rfl, .inl ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .loan) h
          | _ => simp [Value.eraseTag] at ht
      | cyclicResLoan _ _ _ _ _ _ _ c₁ =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | cyclicResLoan _ _ _ _ _ _ _ c₀ =>
              refine ⟨c₀, rfl, .inr ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .loan) h
          | _ => simp [Value.eraseTag] at ht
      | shrLoan _ _ _ c₁ =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | shrLoan _ _ _ c₀ =>
              refine ⟨c₀, rfl, .inr ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .loan) h
          | _ => simp [Value.eraseTag] at ht
      | _ => simp [Value.childAt] at hc
  | bot =>
      cases w with
      | bot o₁ =>
          cases o₁ with
          | none => simp [Value.childAt] at hc
          | some c₁ =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              cases v with
              | bot o₀ =>
                  cases o₀ with
                  | none => simp [Value.eraseTypes] at h
                  | some c₀ =>
                      refine ⟨c₀, rfl, .inr ?_⟩
                      simpa [Value.eraseTypes, Value.childAt] using
                        congrArg (fun x => x.childAt .bot) h
              | _ => simp [Value.eraseTag] at ht
      | deadMutBorrow _ _ _ _ _ o₁ =>
          cases o₁ with
          | none => simp [Value.childAt] at hc
          | some c₁ =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              cases v with
              | deadMutBorrow _ _ _ _ _ o₀ =>
                  cases o₀ with
                  | none => simp [Value.eraseTypes] at h
                  | some c₀ =>
                      refine ⟨c₀, rfl, .inr ?_⟩
                      simpa [Value.eraseTypes, Value.childAt] using
                        congrArg (fun x => x.childAt .bot) h
              | _ => simp [Value.eraseTag] at ht
      | deadShrBorrow _ _ _ o₁ =>
          cases o₁ with
          | none => simp [Value.childAt] at hc
          | some c₁ =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              cases v with
              | deadShrBorrow _ _ _ o₀ =>
                  cases o₀ with
                  | none => simp [Value.eraseTypes] at h
                  | some c₀ =>
                      refine ⟨c₀, rfl, .inr ?_⟩
                      simpa [Value.eraseTypes, Value.childAt] using
                        congrArg (fun x => x.childAt .bot) h
              | _ => simp [Value.eraseTag] at ht
      | _ => simp [Value.childAt] at hc
  | field i =>
      cases w with
      | tuple ws =>
          simp only [Value.childAt] at hc
          cases v with
          | tuple vs =>
              simp only [Value.eraseTypes, Value.tuple.injEq] at h
              exact Values.getElem?_of_eraseTypes h hc
          | _ => simp [Value.eraseTag] at ht
      | adt T n cons αs τs υs ηs ζ φ =>
          simp only [Value.childAt] at hc
          cases v with
          | adt T₀ n₀ cons₀ αs₀ τs₀ υs₀ ηs₀ ζ₀ φ₀ =>
              cases cons with
              | true =>
                  cases cons₀ with
                  | false => simp [Value.eraseTypes] at h
                  | true =>
                      simp only [Value.eraseTypes, Value.adt.injEq] at h
                      exact Values.getElem?_of_eraseTypes h.2.2.2.2.2.1 hc
              | false =>
                  cases cons₀ with
                  | true => simp [Value.eraseTypes] at h
                  | false =>
                      simp only [Value.eraseTypes, Value.adt.injEq] at h
                      obtain rfl := h.2.2.2.2.2.1
                      exact ⟨c', hc, .inl rfl⟩
          | _ => simp [Value.eraseTag] at ht
      | variants T n τs ws V =>
          simp only [Value.childAt] at hc
          cases v with
          | variants T₀ n₀ τs₀ vs V₀ =>
              simp only [Value.eraseTypes, Value.variants.injEq] at h
              exact Values.getElem?_of_eraseTypes h.2.2.2.1 hc
          | _ => simp [Value.eraseTag] at ht
      | _ => simp [Value.childAt] at hc
  | ifThenElse =>
      cases w with
      | ifThenElse _ _ c₁ =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases v with
          | ifThenElse _ _ c₀ =>
              refine ⟨c₀, rfl, .inr ?_⟩
              simpa [Value.eraseTypes, Value.childAt] using congrArg (fun x => x.childAt .ifThenElse) h
          | _ => simp [Value.eraseTag] at ht
      | _ => simp [Value.childAt] at hc

/-- **The reads of two values with the same erasure** are related by the erasure, at the same
    path. -/
theorem Value.read_of_eraseTypes {P : PathElems} :
    ∀ {v w u' : Value}, v.EraseRel w → Read w P u' → ∃ u, Read v P u ∧ u.EraseRel u' := by
  induction P with
  | nil =>
      intro v w u' h hr
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨v, .base rfl rfl, h⟩
  | cons e P ih =>
      intro v w u' h hr
      rcases h with rfl | h
      · exact ⟨u', hr, .inl rfl⟩
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      obtain ⟨c, hc, hcc⟩ := Value.childAt_of_eraseTypes h hc'
      obtain ⟨u, hu, huu⟩ := ih hcc hr'
      exact ⟨u, Read.cons_iff.mpr ⟨c, hc, hu⟩, huu⟩

/-- **Two values with the same erasure keep each other's fold fields**
    (`reports/bc3-hcs-design-v17.md` R24.2, `FoldFieldsKeptV.of_eraseTypes`): a folded value is
    read, with the same fields and hidden lifetimes, at the same path, and so are its folded
    ancestors. -/
theorem Value.FoldFieldsKeptV.of_eraseTypes {v w : Value} (h : w.eraseTypes = v.eraseTypes) :
    v.FoldFieldsKeptV w := by
  have hfold : ∀ {x y : Value}, x.EraseRel y → ∀ {Q : PathElems} {T : String} {n : Nat}
      {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime}
      {ζ : Option Lifetime} {φ : Bool}, Read y Q (.adt T n false αs τs υs ηs ζ φ) →
      ∃ τs₀, Read x Q (.adt T n false αs τs₀ υs ηs ζ φ) := by
    intro x y hxy Q T n αs τs υs ηs ζ φ hr
    obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes hxy hr
    rcases huu with rfl | huu
    · exact ⟨τs, hu⟩
    · obtain ⟨τs₀, rfl⟩ := Value.eq_adt_of_eraseTypes huu
      exact ⟨τs₀, hu⟩
  intro Q' T n αs τs υs ηs ζ φ hr _
  obtain ⟨τs₀, hr₀⟩ := hfold (.inr h.symm) hr
  refine ⟨Q', αs, τs₀, ζ, φ, hr₀, fun a ⟨Q, e, S, T₁, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hP, hQ, ha⟩ => ?_⟩
  obtain ⟨τs₂, hQ'⟩ := hfold (.inr h) hQ
  exact ⟨Q, e, S, T₁, n₁, αs₁, τs₂, υs₁, ηs₁, ζ₁, φ₁, hP, hQ', ha⟩

/-- `Value.FoldFieldsKeptV.of_eraseTypes` up to the strict view of the target, as
    LayoutRestore's `KeptBinding` relates its bindings. -/
theorem Value.FoldFieldsKept.of_eraseTypes {v w v' : Value} (h : w.eraseTypes = v.eraseTypes)
    (h' : v' = w ∨ v' = w.strictView) : v.FoldFieldsKept v' := by
  rcases h' with rfl | rfl
  · exact (Value.FoldFieldsKeptV.of_eraseTypes h).toFoldFieldsKept
  · exact (Value.FoldFieldsKeptV.of_eraseTypes h).strictView

end BorrowCheck.LLBCA

end

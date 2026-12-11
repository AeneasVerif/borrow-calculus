module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HeldLanded
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PromiseKit

@[expose] public section

/-! # The value-level transports across a write (proof layer)

Round m13 (`reports/bc3-w1-m13.md`): moved here, unchanged, from
`Call/Frame/TrackedUncrossableDWrite.lean` (round 35), so that the producers upstream of the
TU-D kit (the operand steps) can use them: the one-step shape of a write (`Value.setChildTuD`,
`Write.cons_tuD`, `Write.reverse_tuD`), and the walk, spines, anchors, deep ⊥, activated contents,
loans and landing subjects kept by a write not (strictly) above the positions they read. The
holder cases (`…write_res_tuD`) stay in `TrackedUncrossableDWrite.lean` (round m292A: row-free,
through `Call/Frame/HolderLink288.lean`). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### One step of a write -/

/-- Proof-only: `v` with its child at `e` replaced by `c` (`v` itself when it has no child at
    `e`); the one-step shape of `Write`. -/
def Value.setChildTuD : Value → PathElem → Value → Value
  | .var a _, .var, c => .var a c
  | .box _, .deref, c => .box c
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p _, .deref, c => .mutBorrow ℓ α₀ α τ_p_0 τ_p c
  | .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c _, .deref, c => .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c
  | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c _, .cycle, c =>
      .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c
  | .virtualMutLoan α₀ α _ τ_f τs, .loan, c => .virtualMutLoan α₀ α c τ_f τs
  | .fakeMutLoan α _, .loan, c => .fakeMutLoan α c
  | .resLoan res ℓ α₀ α τ_p _ vis β₀ β τ_f τs, .loan, c =>
      .resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs
  | .activatedResLoan α τ_p τ_c β τ_f _, .loan, c => .activatedResLoan α τ_p τ_c β τ_f c
  | .activatedResBorrow α τ_p β τ_f _, .loan, c => .activatedResBorrow α τ_p β τ_f c
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs _, .loan, c => .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c
  | .bot (some _) τ, .bot, c => .bot (some c) τ
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some _), .bot, c =>
      .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some c)
  | .deadShrBorrow α τ₀ τ (some _), .bot, c => .deadShrBorrow α τ₀ τ (some c)
  | .shrLoan vis ℓ α _, .loan, c => .shrLoan vis ℓ α c
  | .tuple vs, .field i, c => .tuple (vs.set i c)
  | .adt T n cn h τs vs ηs ζ φ, .field i, c => .adt T n cn h τs (vs.set i c) ηs ζ φ
  | .variants T n τs vs V, .field i, c => .variants T n τs (vs.set i c) V
  | .ifThenElse s b _ τ_i_0 τ, .ifThenElse, c => .ifThenElse s b c τ_i_0 τ
  | v, _, _ => v

/-- **A write below a node is a write in one of its children**, the node otherwise kept. -/
theorem Write.cons_tuD {v x v' : Value} {e : PathElem} {W : PathElems}
    (hw : Write v (e :: W) x v') :
    ∃ c c', v.childAt e = some c ∧ Write c W x c' ∧ v' = v.setChildTuD e c' := by
  cases hw with
  | base hp _ => cases hp
  | var hv hp ho hw' | derefBox hv hp ho hw' | derefMutBorrow hv hp ho hw'
  | cyclicMutBorrow hv hp ho hw' | pinnedMutBorrow hv hp ho hw' | virtualMutLoan hv hp ho hw'
  | fakeMutLoan hv hp ho hw' | bot hv hp ho hw' | shrLoan hv hp ho hw'
  | deadMutBorrow hv hp ho hw' | deadShrBorrow hv hp ho hw'
  | activatedResBorrow hv hp ho hw' | resLoan hv hp ho hw' | activatedResLoan hv hp ho hw'
  | cyclicResLoan hv hp ho hw' | ifThenElse hv hp ho hw' =>
      subst hv ho
      cases hp
      exact ⟨_, _, rfl, hw', rfl⟩
  | fieldTuple hv hi hp ho hw' | fieldAdt hv hi hp ho hw' | fieldVariants hv hi hp ho hw' =>
      subst hv ho
      cases hp
      exact ⟨_, _, hi, hw', rfl⟩

/-- The child at `e` of a node whose child at `e` was replaced. -/
theorem Value.childAt_setChildTuD_self {v c c' : Value} {e : PathElem}
    (h : v.childAt e = some c) : (v.setChildTuD e c').childAt e = some c' := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at h
          simp [Value.setChildTuD, Value.childAt, (List.getElem?_eq_some_iff.mp h).1]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h
  | adt T n cn hd τs vs ηs ζ φ =>
      cases e with
      | field i =>
          simp only [Value.childAt] at h
          simp [Value.setChildTuD, Value.childAt, (List.getElem?_eq_some_iff.mp h).1]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.childAt] at h
          simp [Value.setChildTuD, Value.childAt, (List.getElem?_eq_some_iff.mp h).1]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h
  | bot o τ =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
      | some u =>
          cases e with
          | bot => simp [Value.setChildTuD, Value.childAt]
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o | deadShrBorrow α τ_p τ_c o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
      | some u =>
          cases e with
          | bot => simp [Value.setChildTuD, Value.childAt]
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
  | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
  | var | box | mutBorrow | pinnedMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
  | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan | shrLoan | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.setChildTuD, Value.childAt] at h ⊢

/-- Only a conditional value has a conditional child, and replacing another child keeps it. -/
theorem Value.childAt_ite_setChildTuD {v c' : Value} {e : PathElem} (he : e ≠ .ifThenElse) :
    (v.setChildTuD e c').childAt .ifThenElse = v.childAt .ifThenElse := by
  cases v with
  | ifThenElse =>
      cases e with
      | ifThenElse => exact absurd rfl he
      | var | deref | loan | cycle | bot | field => rfl
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      | some u => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | variants | fnPtr =>
      cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- A write below a node without a conditional child keeps it without one. -/
theorem Write.childAt_ite_none_tuD {v x v' : Value} {W : PathElems} (hw : Write v W x v')
    (hW : W ≠ []) (h : v.childAt .ifThenElse = none) : v'.childAt .ifThenElse = none := by
  cases W with
  | nil => exact absurd rfl hW
  | cons e W =>
      obtain ⟨c, c', hc, -, rfl⟩ := Write.cons_tuD hw
      have he : e ≠ .ifThenElse := by
        rintro rfl
        rw [h] at hc
        cases hc
      rw [Value.childAt_ite_setChildTuD he]
      exact h

/-- A node with a loan child has no other child. -/
theorem Value.childAt_eq_loan_tuD {v w c : Value} {e : PathElem}
    (hl : v.childAt .loan = some w) (hc : v.childAt e = some c) : e = .loan := by
  cases v with
  | virtualMutLoan | fakeMutLoan | resLoan | activatedResLoan | activatedResBorrow
  | cyclicResLoan | shrLoan =>
      cases e with
      | loan => rfl
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | bot o τ => cases o with | none | some => simp [Value.childAt] at hl
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | box | adt
  | variants | fnPtr | ifThenElse => simp [Value.childAt] at hl

/-- Replacing the loan child keeps the node a loan node folded spines pass. -/
theorem Value.foldedSpineAlong_loan_setChildTuD {v c' : Value}
    (h : v.FoldedSpineAlong [.loan]) : (v.setChildTuD .loan c').FoldedSpineAlong [.loan] := by
  cases v with
  | resLoan res =>
      cases res with
      | false => simp [Value.FoldedSpineAlong] at h
      | true => simp [Value.setChildTuD, Value.FoldedSpineAlong]
  | shrLoan | fakeMutLoan | activatedResLoan | activatedResBorrow =>
      simp [Value.setChildTuD, Value.FoldedSpineAlong]
  | bot o τ => cases o with | none | some => simp [Value.FoldedSpineAlong] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow
  | cyclicResBorrow | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse =>
      simp [Value.FoldedSpineAlong] at h

/-- **A write in one child is a write below the node** (the converse of `Write.cons_tuD`). -/
theorem Write.of_cons_tuD {v c x c' : Value} {e : PathElem} {W : PathElems}
    (hc : v.childAt e = some c) (hw : Write c W x c') :
    Write v (e :: W) x (v.setChildTuD e c') := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => exact .fieldTuple rfl hc rfl rfl hw
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt T n cn hd τs vs ηs ζ φ =>
      cases e with
      | field i => exact .fieldAdt rfl hc rfl rfl hw
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field i => exact .fieldVariants rfl hc rfl rfl hw
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | bot o τ =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .bot rfl rfl rfl hw
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .deadMutBorrow rfl rfl rfl hw
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .deadShrBorrow rfl rfl rfl hw
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | var a u =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .var rfl rfl rfl hw
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | box u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .derefBox rfl rfl rfl hw
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .derefMutBorrow rfl rfl rfl hw
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | pinnedMutBorrow =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .pinnedMutBorrow rfl rfl rfl hw
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .cyclicMutBorrow rfl rfl rfl hw
      | var | loan | deref | bot | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .virtualMutLoan rfl rfl rfl hw
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .fakeMutLoan rfl rfl rfl hw
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | shrLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .shrLoan rfl rfl rfl hw
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | resLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .resLoan rfl rfl rfl hw
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .activatedResLoan rfl rfl rfl hw
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrow =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .activatedResBorrow rfl rfl rfl hw
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .cyclicResLoan rfl rfl rfl hw
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .ifThenElse rfl rfl rfl hw
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
  | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- Putting the old child back restores the node. -/
theorem Value.setChildTuD_setChildTuD_self {v c c' : Value} {e : PathElem}
    (hc : v.childAt e = some c) : (v.setChildTuD e c').setChildTuD e c = v := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          simp [Value.setChildTuD, List.set_set]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt T n cn hd τs vs ηs ζ φ =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          simp [Value.setChildTuD, List.set_set]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          simp [Value.setChildTuD, List.set_set]
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot => simp_all [Value.setChildTuD, Value.childAt]
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
  | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | var | box | mutBorrow | pinnedMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
  | resLoan | activatedResLoan | activatedResBorrow | cyclicResLoan | shrLoan | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp_all [Value.setChildTuD, Value.childAt]

/-- A folded spine through `e` is a single spine step at `e` followed by a folded spine of the
    child. -/
theorem Value.foldedSpineAlong_cons_iff {v : Value} {e : PathElem} {Y : PathElems} :
    v.FoldedSpineAlong (e :: Y) ↔
      v.FoldedSpineAlong [e] ∧ ∃ c, v.childAt e = some c ∧ c.FoldedSpineAlong Y := by
  cases v with
  | resLoan res =>
      cases res with
      | true | false =>
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong, Value.childAt]
  | bot o τ =>
      cases o with
      | none | some _ =>
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong, Value.childAt]
  | tuple vs | adt _ _ _ _ _ vs | variants _ _ _ vs _ =>
      cases e with
      | field i =>
          simp only [Value.FoldedSpineAlong, Value.childAt]
          exact ⟨fun ⟨c, hc, hY⟩ => ⟨⟨c, hc, trivial⟩, c, hc, hY⟩,
            fun ⟨_, c, hc, hY⟩ => ⟨c, hc, hY⟩⟩
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.FoldedSpineAlong, Value.childAt]
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
  | fnPtr | ifThenElse =>
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse =>
          simp [Value.FoldedSpineAlong, Value.childAt]

/-- A write strictly below a node keeps its single spine steps. -/
theorem Write.foldedSpineAlong_single {v x v' : Value} {e₁ : PathElem} {P : PathElems}
    (hw : Write v (e₁ :: P) x v') (e : PathElem) :
    v'.FoldedSpineAlong [e] ↔ v.FoldedSpineAlong [e] := by
  have hlen : ∀ (vs : List Value) (i j : Nat) (u : Value),
      (∃ w, (vs.set i u)[j]? = some w ∧ True) ↔ ∃ w, vs[j]? = some w ∧ True := by
    intro vs i j u
    simp only [and_true, ← Option.isSome_iff_exists, List.getElem?_set]
    by_cases h : i = j
    · subst h
      by_cases hl : i < vs.length
      · simp [hl]
      · simp [hl]
    · simp [h]
  cases hw with
  | @resLoan _ _ _ _ _ res _ _ _ _ _ _ _ _ _ _ _ hv hp ho hw' =>
      subst_vars
      cases res with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong]
  | fieldTuple hv hi hp ho hw' =>
      subst_vars
      cases e with
      | field j => exact hlen _ _ j _
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong]
  | fieldAdt hv hi hp ho hw' =>
      subst_vars
      cases e with
      | field j => exact hlen _ _ j _
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong]
  | fieldVariants hv hi hp ho hw' =>
      subst_vars
      cases e with
      | field j => exact hlen _ _ j _
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong]
  | base | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | activatedResLoan | cyclicResLoan
  | ifThenElse =>
      subst_vars
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse => simp_all [Value.FoldedSpineAlong]

/-- Replacing the child at `e'` keeps the other children. -/
theorem Value.childAt_setChildTuD_ne {v c₀ c' : Value} {e e' : PathElem}
    (hc : v.childAt e' = some c₀) (he : e ≠ e') :
    (v.setChildTuD e' c').childAt e = v.childAt e := by
  have hw := Write.of_cons_tuD hc (Write.base (v := c₀) rfl rfl : Write c₀ [] c' c')
  have hpre : ∀ a b : PathElem, [a] <+: [b] → a = b := fun a b ⟨t, ht⟩ => by
    simp only [List.singleton_append, List.cons.injEq] at ht
    exact ht.1
  have hd : PathElems.Disjoint [e'] [e] :=
    ⟨fun h => he (hpre _ _ h).symm, fun h => he (hpre _ _ h)⟩
  refine Option.ext fun r => ⟨fun h₁ => ?_, fun h₁ => ?_⟩
  · obtain ⟨c, hc₁, hr₁⟩ :=
      Read.cons_iff.mp ((Write.read_disjoint_value hw hd).mp
        (Read.cons_iff.mpr ⟨r, h₁, .base rfl rfl⟩))
    rw [← Read.det hr₁ (.base rfl rfl)] at hc₁
    exact hc₁
  · obtain ⟨c, hc₁, hr₁⟩ :=
      Read.cons_iff.mp ((Write.read_disjoint_value hw hd).mpr
        (Read.cons_iff.mpr ⟨r, h₁, .base rfl rfl⟩))
    rw [← Read.det hr₁ (.base rfl rfl)] at hc₁
    exact hc₁

/-! ### The structural walk, the spines and the anchors across a write -/

/-- Proof-only (F6″, fixes N and T): the node `x` written over `n` keeps what the walk's
    type-only steps read at `n` in the landing reading: no held live reservation (`tyResLoan`,
    `Value.HoldsLiveRes`). Round m237A (R-a′): the conjunct "no conditional child" (read by
    `tyIte` before) is deleted, `tyIte` reading no head any more. -/
def Value.HeadKeptTuD (lt : Bool) (n x : Value) : Prop :=
  lt = true → ¬ n.HoldsLiveRes → ¬ x.HoldsLiveRes

/-- A node keeps its own head. -/
theorem Value.HeadKeptTuD.refl (lt : Bool) (n : Value) : Value.HeadKeptTuD lt n n :=
  fun _ => id

/-- In the crossing reading the head is never read. -/
theorem Value.HeadKeptTuD.crossing (n x : Value) : Value.HeadKeptTuD false n x :=
  fun hl => absurd hl Bool.false_ne_true

/-- A live reservation is a reserved loan of status `true`. -/
theorem Value.IsLiveRes.eq_tuD {v : Value} (h : v.IsLiveRes) :
    ∃ ℓ α₀ α τp w vis β₀ β τf τs, v = .resLoan true ℓ α₀ α τp w vis β₀ β τf τs := by
  cases v with
  | resLoan res ℓ α₀ α τp w vis β₀ β τf τs =>
      cases res with
      | true => exact ⟨ℓ, α₀, α, τp, w, vis, β₀, β, τf, τs, rfl⟩
      | false => exact absurd h id
  | _ => exact absurd h id

/-- Replacing a child keeps being a live reservation or not. -/
theorem Value.isLiveRes_setChildTuD {v c : Value} {e : PathElem} :
    (v.setChildTuD e c).IsLiveRes ↔ v.IsLiveRes := by
  cases v with
  | resLoan res =>
      cases e with
      | loan =>
          cases res with
          | true => exact Iff.rfl
          | false => exact Iff.rfl
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.setChildTuD]
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
      | some u =>
          cases e with
          | bot => simp [Value.setChildTuD, Value.IsLiveRes]
          | var | deref | loan | cycle | field | ifThenElse => rfl
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
  | adt | variants | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.setChildTuD, Value.IsLiveRes]

/-- **Holding a live reservation, one step up** (fix T, the subtree-level kit): a node whose
    child `c` is replaced by `c'` holds a live reservation only if it did, when `c'` holds one only
    if `c` does. -/
theorem Value.holdsLiveRes_setChildTuD {v c c' : Value} {e : PathElem}
    (hc : v.childAt e = some c) (hcc : c'.HoldsLiveRes → c.HoldsLiveRes)
    (h : (v.setChildTuD e c').HoldsLiveRes) : v.HoldsLiveRes := by
  cases v with
  | resLoan res =>
      cases e with
      | loan =>
          cases res with
          | true => trivial
          | false => simp [Value.setChildTuD, Value.HoldsLiveRes] at h
      | _ => simp [Value.childAt] at hc
  | shrLoan vis ℓ α w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact hcc h
      | _ => simp [Value.childAt] at hc
  | fakeMutLoan α w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact hcc h
      | _ => simp [Value.childAt] at hc
  | ifThenElse s b w τi τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact hcc h
      | _ => simp [Value.childAt] at hc
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => cases e with | _ => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot => simp [Value.setChildTuD, Value.HoldsLiveRes] at h
          | _ => simp [Value.childAt] at hc
  | _ => cases e with | _ => simp [Value.setChildTuD, Value.HoldsLiveRes] at h

/-- A node with a loan child, no live reservation, holds a live reservation only through it. -/
theorem Value.holdsLiveRes_of_loanChild {n c : Value} (hc : n.childAt .loan = some c)
    (hn : ¬ n.IsLiveRes) (h : n.HoldsLiveRes) : c.HoldsLiveRes := by
  cases n with
  | shrLoan vis ℓ α w =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact h
  | fakeMutLoan α w =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact h
  | resLoan res =>
      cases res with
      | true => exact absurd trivial hn
      | false => exact h.elim
  | ifThenElse => simp [Value.childAt] at hc
  | _ => simp [Value.HoldsLiveRes] at h

/-- **A write keeps a node holding no live reservation** when the written node holds one only if
    the replaced node does. -/
theorem Write.holdsLiveRes_back {v x v' : Value} {W : PathElems} (hw : Write v W x v')
    (hxH : x.HoldsLiveRes → ∀ n, Read v W n → n.HoldsLiveRes) (h : v'.HoldsLiveRes) :
    v.HoldsLiveRes := by
  induction W generalizing v v' with
  | nil =>
      obtain rfl : v' = x := by cases hw with | base _ ho => exact ho | _ => contradiction
      exact hxH h v (.base rfl rfl)
  | cons e W ih =>
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      exact Value.holdsLiveRes_setChildTuD hc
        (fun h' => ih hw' (fun hx n hr => hxH hx n (Read.cons_iff.mpr ⟨c, hc, hr⟩)) h') h

/-- A write strictly below a node keeps it being a live reservation or not. -/
theorem Write.isLiveRes_tuD {v x v' : Value} {W : PathElems} (hw : Write v W x v')
    (hW : W ≠ []) : v'.IsLiveRes ↔ v.IsLiveRes := by
  cases W with
  | nil => exact absurd rfl hW
  | cons e W =>
      obtain ⟨c, c', -, -, rfl⟩ := Write.cons_tuD hw
      exact Value.isLiveRes_setChildTuD

/-- A write strictly below a node keeps its head (`Value.HeadKeptTuD`), when the written node
    holds a live reservation only if the replaced one does (`hxH`). -/
theorem Write.headKept_tuD {lt : Bool} {v x v' : Value} {W : PathElems} (hw : Write v W x v')
    (hxH : x.HoldsLiveRes → ∀ n, Read v W n → n.HoldsLiveRes) :
    Value.HeadKeptTuD lt v v' :=
  fun _ h h' => h (Write.holdsLiveRes_back hw hxH h')

/-- The node at the end of a write keeps the head of a node strictly above, or is `x`. -/
theorem Write.headKept_end_tuD {lt : Bool} {v x v' : Value} {W : PathElems}
    (hw : Write v W x v') (hxH : x.HoldsLiveRes → ∀ n, Read v W n → n.HoldsLiveRes)
    (hx : W = [] → Value.HeadKeptTuD lt v x) : Value.HeadKeptTuD lt v v' := by
  cases W with
  | nil =>
      obtain rfl : v' = x := by cases hw with | base _ ho => exact ho | _ => contradiction
      exact hx rfl
  | cons _ _ => exact Write.headKept_tuD hw hxH

/-- **The structural walk is kept by a write that is not strictly above its end**; at its end, the
    new node keeps the head the walk's type-only steps read (`hx`, F6″). -/
theorem Value.StructAtD.write_tuD {lt : Bool} {v : Value} {τ : BC.Ty} {P : PathElems}
    {u : BC.Ty} (h : Value.StructAtD D lt v τ P u) {W : PathElems} {x v' : Value}
    (hw : Write v W x v') (hW : ∀ e Y, P ≠ W ++ e :: Y)
    (hx : W = P → ∀ n, Read v W n → Value.HeadKeptTuD lt n x)
    (hxH : lt = true → x.HoldsLiveRes → ∀ n, Read v W n → n.HoldsLiveRes := by
      intro _ h; simp [Value.HoldsLiveRes] at h) :
    Value.StructAtD D lt v' τ P u := by
  induction h generalizing W v' with
  | nil => exact .nil
  | tyIte hlt _ _ ih₀ ih₁ => exact .tyIte hlt (ih₀ hw hW hx hxH) (ih₁ hw hW hx hxH)
  | botBelow hlt => exact .botBelow hlt
  | tyMutLoan hlt _ ih => exact .tyMutLoan hlt (ih hw hW hx hxH)
  | tyShrLoan hlt _ ih => exact .tyShrLoan hlt (ih hw hW hx hxH)
  | tyMutLoanE _ ih => exact .tyMutLoanE (ih hw hW hx hxH)
  | tyShrLoanE _ ih => exact .tyShrLoanE (ih hw hW hx hxH)
  | @tyResLoan v₀ α τ_p τ_c β τ_f u P hlt hres _ ih =>
      refine .tyResLoan hlt ((Write.headKept_end_tuD hw (hxH hlt) fun hW₀ => ?_) hlt hres)
        (ih hw hW hx hxH)
      subst hW₀
      cases P with
      | nil => exact hx rfl v₀ (.base rfl rfl)
      | cons e Y => exact absurd rfl (hW e Y)
  | @resLoanCur ℓ α₀ α τp w vis β₀ β τf τs α' τ_p τ_c β' τ_f u P hlt _ ih =>
      cases W with
      | nil => exact absurd rfl (hW .loan P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .resLoanCur hlt (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (fun hlt hxh n hr => hxH hlt hxh n (Read.cons_iff.mpr ⟨_, hcc, hr⟩)))
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P _ ih =>
      cases W with
      | nil => exact absurd rfl (hW .ifThenElse P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .ite (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (fun hlt hxh n hr => hxH hlt hxh n (Read.cons_iff.mpr ⟨_, hcc, hr⟩)))
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | @vIte s b w τ_i_0 τ' τ u P _ ih =>
      cases W with
      | nil => exact absurd rfl (hW .ifThenElse P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .vIte (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (fun hlt hxh n hr => hxH hlt hxh n (Read.cons_iff.mpr ⟨_, hcc, hr⟩)))
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | @vLoan v₀ w τ u P hl hsp hres h' ih =>
      cases W with
      | nil => exact absurd rfl (hW .loan P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          obtain rfl := Value.childAt_eq_loan_tuD hl hc
          rw [hl] at hc
          cases hc
          exact .vLoan (Value.childAt_setChildTuD_self hl)
            (fun hlt => Value.foldedSpineAlong_loan_setChildTuD (hsp hlt))
            (fun h₁ => hres (Value.isLiveRes_setChildTuD.mp h₁))
            (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
              (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
              (fun hlt hxh n hr => hxH hlt hxh n (Read.cons_iff.mpr ⟨_, hcc, hr⟩)))
  | @box w τ u P _ ih =>
      cases W with
      | nil => exact absurd rfl (hW .deref P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .box (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (fun hlt hxh n hr => hxH hlt hxh n (Read.cons_iff.mpr ⟨_, hcc, hr⟩)))
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @mutBorrow ℓ α₀ α τp0 τp w β τ_p τ_c u P _ ih =>
      cases W with
      | nil => exact absurd rfl (hW .deref P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .mutBorrow (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (fun hlt hxh n hr => hxH hlt hxh n (Read.cons_iff.mpr ⟨_, hcc, hr⟩)))
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @resBorrow ℓ α₀ α τp0 τp w α' τ_c β τ_f u P hlt _ ih =>
      cases W with
      | nil => exact absurd rfl (hW .deref P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact .resBorrow hlt (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (fun hlt hxh n hr => hxH hlt hxh n (Read.cons_iff.mpr ⟨_, hcc, hr⟩)))
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @tuple ws τs i w τ u P hwi hτ h' ih =>
      cases W with
      | nil => exact absurd rfl (hW (.field i) P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hji : j = i
              · subst hji
                rw [hwi] at hc
                cases hc
                exact .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwi).1) hτ
                  (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                    (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (fun hlt hxh n hr => hxH hlt hxh n (Read.cons_iff.mpr ⟨_, hcc, hr⟩)))
              · exact .tuple (by rw [List.getElem?_set_ne hji]; exact hwi) hτ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @cons T n cn hd τs' vs ηs ζ φ τs υs k w υ u P hwk hυ h' ih =>
      cases W with
      | nil => exact absurd rfl (hW (.field k) P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hjk : j = k
              · subst hjk
                rw [hwk] at hc
                cases hc
                exact .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ
                  (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                    (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (fun hlt hxh n hr => hxH hlt hxh n (Read.cons_iff.mpr ⟨_, hcc, hr⟩)))
              · exact .cons (by rw [List.getElem?_set_ne hjk]; exact hwk) hυ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @variants T n cn hd τs' vs ηs ζ φ τs Vv υs k w υ u P hltV hnV hwk hυ h' ih =>
      cases W with
      | nil => exact absurd rfl (hW (.field k) P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hjk : j = k
              · subst hjk
                rw [hwk] at hc
                cases hc
                exact .variants hltV hnV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ
                  (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                    (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (fun hlt hxh n hr => hxH hlt hxh n (Read.cons_iff.mpr ⟨_, hcc, hr⟩)))
              · exact .variants hltV hnV (by rw [List.getElem?_set_ne hjk]; exact hwk) hυ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @adt T n cn hd τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hwk hτ h' ih =>
      cases W with
      | nil => exact absurd rfl (hW (.field k) P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hjk : j = k
              · subst hjk
                rw [hwk] at hc
                cases hc
                exact .adt hT (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hτ
                  (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                    (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (fun hlt hxh n hr => hxH hlt hxh n (Read.cons_iff.mpr ⟨_, hcc, hr⟩)))
              · exact .adt hT (by rw [List.getElem?_set_ne hjk]; exact hwk) hτ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @vField T n τs₀ vs V₀ τ k w υ u P hlt hwk hυ h' ih =>
      cases W with
      | nil => exact absurd rfl (hW (.field k) P)
      | cons e W =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hcc := hc
          cases e with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hjk : j = k
              · subst hjk
                rw [hwk] at hc
                cases hc
                exact .vField hlt (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ
                  (ih hw' (fun e Y h => hW e Y (by rw [h]; rfl))
                    (fun h n hr => hx (by rw [h]) n (Read.cons_iff.mpr ⟨_, hcc, hr⟩))
                (fun hlt hxh n hr => hxH hlt hxh n (Read.cons_iff.mpr ⟨_, hcc, hr⟩)))
              · exact .vField hlt (by rw [List.getElem?_set_ne hjk]; exact hwk) hυ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **Folded spines are kept by a write that is not strictly above their end.** -/
theorem Value.FoldedSpineAlong.write_tuD : ∀ {P : PathElems} {v : Value} {W : PathElems}
    {x v' : Value}, v.FoldedSpineAlong P → Write v W x v' → (∀ e Y, P ≠ W ++ e :: Y) →
    v'.FoldedSpineAlong P
  | [], _, _, _, _, _, _, _ => trivial
  | e :: P, v, W, x, v', h, hw, hW => by
      cases W with
      | nil => exact absurd rfl (hW e P)
      | cons e' W =>
          obtain ⟨hs, c, hc, hP⟩ := Value.foldedSpineAlong_cons_iff.mp h
          refine Value.foldedSpineAlong_cons_iff.mpr
            ⟨(Write.foldedSpineAlong_single hw e).mpr hs, ?_⟩
          obtain ⟨c₀, c', hc₀, hw', rfl⟩ := Write.cons_tuD hw
          by_cases he : e = e'
          · subst he
            rw [hc] at hc₀
            cases hc₀
            exact ⟨c', Value.childAt_setChildTuD_self hc,
              Value.FoldedSpineAlong.write_tuD hP hw' fun e₂ Y h => hW e₂ Y (by rw [h]; rfl)⟩
          · exact ⟨c, by rw [Value.childAt_setChildTuD_ne hc₀ he]; exact hc, hP⟩

/-- A folded spine through `A ++ B` is a spine through `A` followed by one through `B`. -/
theorem Value.FoldedSpineAlong.append_iff_tuD : ∀ {A B : PathElems} {v n : Value},
    Read v A n → (v.FoldedSpineAlong (A ++ B) ↔ v.FoldedSpineAlong A ∧ n.FoldedSpineAlong B)
  | [], B, v, n, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      simp [Value.FoldedSpineAlong]
  | e :: A, B, v, n, hr => by
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      rw [List.cons_append, Value.foldedSpineAlong_cons_iff (Y := A ++ B),
        Value.foldedSpineAlong_cons_iff (Y := A)]
      constructor
      · rintro ⟨hs, c', hc', h⟩
        rw [hc] at hc'
        cases hc'
        obtain ⟨h₁, h₂⟩ := (Value.FoldedSpineAlong.append_iff_tuD hr').mp h
        exact ⟨⟨hs, c, hc, h₁⟩, h₂⟩
      · rintro ⟨⟨hs, c', hc', h₁⟩, h₂⟩
        rw [hc] at hc'
        cases hc'
        exact ⟨hs, c, hc, (Value.FoldedSpineAlong.append_iff_tuD hr').mpr ⟨h₁, h₂⟩⟩

/-- **A node read at a path not below a write** is read after it, unchanged or written strictly
    below. -/
theorem Write.read_not_below_tuD {root root' x n : Value} {W R : PathElems}
    (hw : Write root W x root') (hr : Read root R n) (hW : ¬ W <+: R) :
    ∃ n', Read root' R n' ∧ (n' = n ∨ ∃ Z, W = R ++ Z ∧ Z ≠ [] ∧ Write n Z x n') := by
  by_cases hR : R <+: W
  · obtain ⟨Z, rfl⟩ := hR
    have hZ : Z ≠ [] := by
      rintro rfl
      exact hW (by simp)
    obtain ⟨n₁, out, hr₁, hw₁, hw₂⟩ := Write.split hw
    obtain rfl := Read.det hr₁ hr
    exact ⟨out, hw₂.readback, .inr ⟨Z, rfl, hZ, hw₁⟩⟩
  · exact ⟨n, (Write.read_disjoint_value hw ⟨hW, hR⟩).mpr hr, .inl rfl⟩

/-- A write strictly below a folded or constructed value keeps its header. -/
theorem Write.adt_fwd_tuD {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {Z : PathElems} {x n' : Value} (hw : Write (.adt T n c h τs vs ηs ζ φ) Z x n')
    (hZ : Z ≠ []) : ∃ vs', n' = .adt T n c h τs vs' ηs ζ φ := by
  cases Z with
  | nil => exact absurd rfl hZ
  | cons e Z =>
      obtain ⟨c₀, c', hc, -, rfl⟩ := Write.cons_tuD hw
      cases e with
      | field i => exact ⟨_, rfl⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- A write strictly below an activated reserved borrow keeps its fields. -/
theorem Write.arb_fwd_tuD {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value}
    {Z : PathElems} {x n' : Value} (hw : Write (.activatedResBorrow α τ_p β τ_f c) Z x n')
    (hZ : Z ≠ []) : ∃ c', n' = .activatedResBorrow α τ_p β τ_f c' := by
  cases Z with
  | nil => exact absurd rfl hZ
  | cons e Z =>
      obtain ⟨c₀, c', hc, -, rfl⟩ := Write.cons_tuD hw
      cases e with
      | loan => exact ⟨_, rfl⟩
      | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- A write strictly below an activated reserved loan keeps its fields. -/
theorem Write.arl_fwd_tuD {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value}
    {Z : PathElems} {x n' : Value} (hw : Write (.activatedResLoan α τ_p τ_c β τ_f c) Z x n')
    (hZ : Z ≠ []) : ∃ c', n' = .activatedResLoan α τ_p τ_c β τ_f c' := by
  cases Z with
  | nil => exact absurd rfl hZ
  | cons e Z =>
      obtain ⟨c₀, c', hc, -, rfl⟩ := Write.cons_tuD hw
      cases e with
      | loan => exact ⟨_, rfl⟩
      | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- A write strictly below a mutable borrow keeps its head. -/
theorem Write.mutBorrow_fwd_tuD {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {Z : PathElems} {x n' : Value}
    (hw : Write (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) Z x n') (hZ : Z ≠ []) :
    ∃ w', n' = .mutBorrow ℓ α₀ α τ_p_0 τ_p w' := by
  cases Z with
  | nil => exact absurd rfl hZ
  | cons e Z =>
      obtain ⟨c₀, c', hc, -, rfl⟩ := Write.cons_tuD hw
      cases e with
      | deref => exact ⟨_, rfl⟩
      | var | loan | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- A write strictly below a loan keeps it a loan of the same initial lifetime. -/
theorem Value.LoanAt.fwd_tuD {n n' x : Value} {Z : PathElems} {α₀ : Lifetime}
    (h : n.LoanAt [] α₀) (hw : Write n Z x n') (hZ : Z ≠ []) : n'.LoanAt [] α₀ := by
  cases Z with
  | nil => exact absurd rfl hZ
  | cons e Z =>
      obtain ⟨c₀, c', hc, -, rfl⟩ := Write.cons_tuD hw
      rcases h with ⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩
      · obtain rfl := Read.det hr (.base rfl rfl)
        cases e with
        | var | deref | loan | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc
      · obtain rfl := Read.det hr (.base rfl rfl)
        cases e with
        | loan => exact .inr ⟨α, c', τ_f, τs, .base rfl rfl⟩
        | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- A prefix of `Q ++ R` that is not a prefix of `Q` extends `Q` by a nonempty prefix of `R`. -/
theorem List.prefix_append_cases_tuD {W Q R : PathElems} (h : W <+: Q ++ R) (hQ : ¬ W <+: Q) :
    ∃ Z, W = Q ++ Z ∧ Z <+: R ∧ Z ≠ [] := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append Q R) with h' | ⟨Z, rfl⟩
  · exact absurd h' hQ
  · refine ⟨Z, rfl, (List.prefix_append_right_inj Q).mp h, ?_⟩
    rintro rfl
    exact hQ (by simp)

/-- A write at the root is the written node. -/
theorem Write.nil_eq_tuD {v x v' : Value} (hw : Write v [] x v') : v' = x := by
  cases hw with
  | base _ ho => exact ho
  | var _ hp | derefBox _ hp | derefMutBorrow _ hp | cyclicMutBorrow _ hp | pinnedMutBorrow _ hp
  | virtualMutLoan _ hp | fakeMutLoan _ hp | bot _ hp | shrLoan _ hp | activatedResBorrow _ hp
  | deadMutBorrow _ hp | deadShrBorrow _ hp
  | resLoan _ hp | activatedResLoan _ hp | cyclicResLoan _ hp | ifThenElse _ hp => cases hp
  | fieldTuple _ _ hp | fieldAdt _ _ hp | fieldVariants _ _ hp => cases hp

/-- **A write is undone by writing the replaced node back.** -/
theorem Write.reverse_tuD {v x v' u : Value} {W : PathElems} (hw : Write v W x v')
    (hr : Read v W u) : Write v' W u v := by
  induction W generalizing v v' with
  | nil =>
      obtain rfl : v' = x := by cases hw with | base _ ho => exact ho | _ => contradiction
      obtain rfl := Read.det hr (.base rfl rfl)
      exact .base rfl rfl
  | cons e W ih =>
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      have hback := ih hw' hrc
      have h := Write.of_cons_tuD (Value.childAt_setChildTuD_self (c' := c') hc) hback
      rwa [Value.setChildTuD_setChildTuD_self hc] at h

/-- A loan read at `P` is a loan node read at `P`. -/
theorem Value.LoanAt.split_tuD {root : Value} {P : PathElems} {α₀ : Lifetime}
    (h : root.LoanAt P α₀) : ∃ n, Read root P n ∧ n.LoanAt [] α₀ := by
  rcases h with ⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩
  · exact ⟨_, hr, .inl ⟨vis, ℓ, α, τ_f, τs, .base rfl rfl⟩⟩
  · exact ⟨_, hr, .inr ⟨α, v, τ_f, τs, .base rfl rfl⟩⟩

/-- A loan node read at `P` is a loan at `P`. -/
theorem Value.LoanAt.of_read_tuD {root n : Value} {P : PathElems} {α₀ : Lifetime}
    (hr : Read root P n) (h : n.LoanAt [] α₀) : root.LoanAt P α₀ := by
  rcases h with ⟨vis, ℓ, α, τ_f, τs, hn⟩ | ⟨α, v, τ_f, τs, hn⟩
  · obtain rfl := Read.det hn (.base rfl rfl)
    exact .inl ⟨vis, ℓ, α, τ_f, τs, hr⟩
  · obtain rfl := Read.det hn (.base rfl rfl)
    exact .inr ⟨α, v, τ_f, τs, hr⟩

/-- **A loan is kept by a write not above it.** -/
theorem Value.LoanAt.write_tuD {root root' x : Value} {W P : PathElems} {α₀ : Lifetime}
    (h : root.LoanAt P α₀) (hw : Write root W x root') (hW : ¬ W <+: P) : root'.LoanAt P α₀ := by
  obtain ⟨n, hr, hn⟩ := h.split_tuD
  obtain ⟨n', hr', hn'⟩ := Write.read_not_below_tuD hw hr hW
  rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact Value.LoanAt.of_read_tuD hr' hn
  · exact Value.LoanAt.of_read_tuD hr' (hn.fwd_tuD hwZ hZ)

/-- A hard loan read at `P` is a hard loan node read at `P`. -/
theorem Value.HardLoanAt.split_tuD {root : Value} {P : PathElems} {a : Lifetime}
    (h : root.HardLoanAt P a) : ∃ n, Read root P n ∧ n.HardLoanAt [] a := by
  rcases h with hl | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩
  · obtain ⟨n, hr, hn⟩ := hl.split_tuD
    exact ⟨n, hr, .inl hn⟩
  · exact ⟨_, hr, .inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, .base rfl rfl, ha⟩⟩

/-- A hard loan node read at `P` is a hard loan at `P`. -/
theorem Value.HardLoanAt.of_read_tuD {root n : Value} {P : PathElems} {a : Lifetime}
    (hr : Read root P n) (h : n.HardLoanAt [] a) : root.HardLoanAt P a := by
  rcases h with hl | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hn, ha⟩
  · exact .inl (Value.LoanAt.of_read_tuD hr hl)
  · obtain rfl := Read.det hn (.base rfl rfl)
    exact .inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩

/-- A write strictly below a hard loan keeps it a hard loan of the same lifetime. -/
theorem Value.HardLoanAt.fwd_tuD {n n' x : Value} {Z : PathElems} {a : Lifetime}
    (h : n.HardLoanAt [] a) (hw : Write n Z x n') (hZ : Z ≠ []) : n'.HardLoanAt [] a := by
  rcases h with hl | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hn, ha⟩
  · exact .inl (hl.fwd_tuD hw hZ)
  · obtain rfl := Read.det hn (.base rfl rfl)
    cases Z with
    | nil => exact absurd rfl hZ
    | cons e Z =>
        obtain ⟨c₀, c', hc, -, rfl⟩ := Write.cons_tuD hw
        cases e with
        | loan => exact .inr ⟨ℓ, α₀, α, τ_p, c', vis, β₀, β, τ_f, τs, .base rfl rfl, ha⟩
        | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **A hard loan is kept by a write not above it.** -/
theorem Value.HardLoanAt.write_tuD {root root' x : Value} {W P : PathElems} {a : Lifetime}
    (h : root.HardLoanAt P a) (hw : Write root W x root') (hW : ¬ W <+: P) :
    root'.HardLoanAt P a := by
  obtain ⟨n, hr, hn⟩ := h.split_tuD
  obtain ⟨n', hr', hn'⟩ := Write.read_not_below_tuD hw hr hW
  rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact Value.HardLoanAt.of_read_tuD hr' hn
  · exact Value.HardLoanAt.of_read_tuD hr' (hn.fwd_tuD hwZ hZ)

/-- A write strictly below a soft node keeps it a soft node of the same trigger lifetime. -/
theorem Value.SoftNode.fwd_tuD {n n' x : Value} {Z : PathElems} {a : Lifetime}
    (h : n.SoftNode a) (hw : Write n Z x n') (hZ : Z ≠ []) : n'.SoftNode a := by
  cases Z with
  | nil => exact absurd rfl hZ
  | cons e Z =>
      obtain ⟨c₀, c', hc, -, rfl⟩ := Write.cons_tuD hw
      cases n with
      | resLoan res =>
          cases res with
          | false =>
              cases e with
              | loan => exact h
              | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc
          | true => exact h.elim
      | cyclicResLoan =>
          cases e with
          | loan => exact h
          | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc
      | _ => exact h.elim

/-- A landing subject read at `P` is a landing subject node read at `P`. -/
theorem Value.LandSubjectAt.split_tuD {root : Value} {P : PathElems} {a : Lifetime}
    (h : root.LandSubjectAt P a) : ∃ n, Read root P n ∧ n.LandSubjectAt [] a := by
  rcases h with h | h
  · obtain ⟨n, hr, hn⟩ := h.split_tuD
    exact ⟨n, hr, .inl hn⟩
  · obtain ⟨n, hr, hn⟩ := Value.softLoanAt_iff.mp h
    exact ⟨n, hr, .inr (Value.softLoanAt_iff.mpr ⟨n, .base rfl rfl, hn⟩)⟩

/-- A landing subject node read at `P` is a landing subject at `P`. -/
theorem Value.LandSubjectAt.of_read_tuD {root n : Value} {P : PathElems} {a : Lifetime}
    (hr : Read root P n) (h : n.LandSubjectAt [] a) : root.LandSubjectAt P a := by
  rcases h with h | h
  · exact .inl (Value.HardLoanAt.of_read_tuD hr h)
  · obtain ⟨m, hm, hn⟩ := Value.softLoanAt_iff.mp h
    obtain rfl := Read.det hm (.base rfl rfl)
    exact .inr (Value.softLoanAt_iff.mpr ⟨m, hr, hn⟩)

/-- A `⊥` node with no content holds no landing subject. -/
theorem Value.bot_none_not_landSubjectAt_tuD {τ : BC.Ty} {P : PathElems} {a : Lifetime} :
    ¬ (Value.bot none τ).LandSubjectAt P a := by
  intro h
  obtain ⟨n, hr, hn⟩ := Value.LandSubjectAt.split_tuD h
  cases P with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      rcases hn with ((⟨_, _, _, _, _, hr'⟩ | ⟨_, _, _, _, hr'⟩) |
          ⟨_, _, _, _, _, _, _, _, _, _, hr', -⟩) | hs
      · cases Read.det hr' (.base rfl rfl)
      · cases Read.det hr' (.base rfl rfl)
      · cases Read.det hr' (.base rfl rfl)
      · obtain ⟨m, hm, hsn⟩ := Value.softLoanAt_iff.mp hs
        obtain rfl := Read.det hm (.base rfl rfl)
        exact hsn.elim
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- A write strictly below a landing subject keeps it one of the same lifetime. -/
theorem Value.LandSubjectAt.fwd_tuD {n n' x : Value} {Z : PathElems} {a : Lifetime}
    (h : n.LandSubjectAt [] a) (hw : Write n Z x n') (hZ : Z ≠ []) : n'.LandSubjectAt [] a := by
  rcases h with h | h
  · exact .inl (h.fwd_tuD hw hZ)
  · obtain ⟨m, hm, hn⟩ := Value.softLoanAt_iff.mp h
    obtain rfl := Read.det hm (.base rfl rfl)
    exact .inr (Value.softLoanAt_iff.mpr ⟨n', .base rfl rfl, hn.fwd_tuD hw hZ⟩)

/-- **A landing subject is kept by a write not above it.** -/
theorem Value.LandSubjectAt.write_tuD {root root' x : Value} {W P : PathElems} {a : Lifetime}
    (h : root.LandSubjectAt P a) (hw : Write root W x root') (hW : ¬ W <+: P) :
    root'.LandSubjectAt P a := by
  obtain ⟨n, hr, hn⟩ := Value.LandSubjectAt.split_tuD h
  obtain ⟨n', hr', hn'⟩ := Write.read_not_below_tuD hw hr hW
  rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact Value.LandSubjectAt.of_read_tuD hr' hn
  · exact Value.LandSubjectAt.of_read_tuD hr' (Value.LandSubjectAt.fwd_tuD hn hwZ hZ)

/-- A node no folded spine leaves is no live reservation (a live reservation's loan step is a
    folded spine step). -/
theorem Value.not_isLiveRes_of_noSpine_tuD {x : Value}
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) : ¬ x.IsLiveRes := by
  intro h
  cases x with
  | resLoan res =>
      cases res with
      | true => exact hxS .loan [] trivial
      | false => exact h
  | _ => exact h

/-- A node no folded spine leaves holds no live reservation (fix T): the holders are spine-passing
    loan and conditional nodes. -/
theorem Value.not_holdsLiveRes_of_noSpine_tuD {x : Value}
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) : ¬ x.HoldsLiveRes := by
  intro h
  cases x with
  | resLoan res =>
      cases res with
      | true => exact hxS .loan [] trivial
      | false => exact h
  | shrLoan => exact hxS .loan [] trivial
  | fakeMutLoan => exact hxS .loan [] trivial
  | ifThenElse => exact hxS .ifThenElse [] trivial
  | _ => exact h

/-- A node that is no mutable loan and no live reservation is no hard loan. -/
theorem Value.not_hardLoanAt_tuD {x : Value} (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hres : ¬ x.IsLiveRes) : ∀ α, ¬ x.HardLoanAt [] α := by
  rintro α (hl | ⟨ℓ, α₀, α', τ_p, v_c, vis, β₀, β, τ_f, τs, hn, -⟩)
  · exact hxL α hl
  · obtain rfl := Read.det hn (.base rfl rfl)
    exact hres trivial

/-- **A typing anchor is kept by a write not above it**; its typed node is kept, or written
    strictly below. -/
theorem Value.TypeAnchor.write_tuD {root root' x v : Value} {W Q : PathElems} {τ : BC.Ty}
    (h : root.TypeAnchor D Q v τ) (hw : Write root W x root') (hW : ¬ W <+: Q)
    (hxH : x.HoldsLiveRes → ∀ n, Read root W n → n.HoldsLiveRes := by
      intro h; simp [Value.HoldsLiveRes] at h) :
    ∃ v', root'.TypeAnchor D Q v' τ ∧ (v' = v ∨ ∃ Z, W = Q ++ Z ∧ Z ≠ [] ∧ Write v Z x v') := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  obtain ⟨v', hrQ', hv'⟩ := Write.read_not_below_tuD hw hrQ hW
  have hQ₀ : Q₀ <+: Q := by
    rcases hcase with ⟨k, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ |
        ⟨-, -, -, -, -, -, rfl, -⟩
    · exact List.prefix_append _ _
    · exact List.prefix_append _ _
    · exact List.prefix_append _ _
  have hW₀ : ¬ W <+: Q₀ := fun h' => hW (h'.trans hQ₀)
  have hsp' : root'.FoldedSpineAlong Q₀ :=
    Value.FoldedSpineAlong.write_tuD hsp hw fun e Y he => hW₀ ⟨e :: Y, he.symm⟩
  refine ⟨v', ⟨Q₀, hsp', hrQ', ?_⟩, hv'⟩
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, hτe⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hres, hτe⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrK hW₀
    obtain ⟨vs', rfl⟩ : ∃ vs', n' = .adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨vs, rfl⟩
      · exact Write.adt_fwd_tuD hwZ hZ
    exact .inl ⟨k, T, n, αs, θ₀, τs, vs', ηs, ζ, φ, T_d, rfl, hrn', hT, hτ⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrB hW₀
    obtain ⟨c', rfl⟩ : ∃ c', n' = .activatedResBorrow α τ_p β τ_f c' := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨c, rfl⟩
      · exact Write.arb_fwd_tuD hwZ hZ
    exact .inr (.inl ⟨α, τ_p, β, τ_f, c', rfl, hrn', hτe⟩)
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrL hW₀
    obtain ⟨c₁, rfl, hc₁, hres₁⟩ : ∃ c₁, n' = .activatedResLoan α τ_p τ_c β τ_f c₁ ∧
        c₁.FoldedSpineAlong [.loan] ∧ ¬ c₁.HoldsLiveRes := by
      rcases hn' with rfl | ⟨Z, hWZ, hZ, hwZ⟩
      · exact ⟨c, rfl, hcs, hres⟩
      · cases Z with
        | nil => exact absurd rfl hZ
        | cons e Z =>
            obtain ⟨c₀, c', hc, hwc, rfl⟩ := Write.cons_tuD hwZ
            cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                refine ⟨c', rfl, ?_⟩
                cases Z with
                | nil => exact absurd ⟨[.loan], by rw [hWZ]; simp⟩ hW
                | cons e₁ Z =>
                    refine ⟨(Write.foldedSpineAlong_single hwc .loan).mpr hcs,
                      fun h => hres (Write.holdsLiveRes_back hwc (fun hx n hn => ?_) h)⟩
                    refine hxH hx n ?_
                    rw [hWZ]
                    exact hrL.append (Read.cons_iff.mpr ⟨_, rfl, hn⟩)
            | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc
    exact .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c₁, rfl, hrn', hc₁, hres₁, hτe⟩)

/-- **Deep below ⊥ is kept by a write not above the path.** -/
theorem Value.BelowBotD.write_tuD {root root' x : Value} {W S : PathElems}
    (h : root.BelowBotD D S) (hw : Write root W x root') (hW : ¬ W <+: S)
    (hxH : x.HoldsLiveRes → ∀ n, Read root W n → n.HoldsLiveRes := by
      intro h; simp [Value.HoldsLiveRes] at h) :
    root'.BelowBotD D S := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  have hrQ : Read root Q v := by obtain ⟨_, -, hrQ, -⟩ := hanc; exact hrQ
  have hWQ : ¬ W <+: Q := fun h' =>
    hW (h'.trans (by simp [List.append_assoc]))
  obtain ⟨v', hanc', hv'⟩ := hanc.write_tuD hw hWQ hxH
  refine ⟨Q, v', τ, S₁, S₂, A, rfl, hanc', ?_⟩
  rcases hv' with rfl | ⟨Z, rfl, -, hwZ⟩
  · exact hst
  · refine hst.write_tuD hwZ (fun e Y he => hW ?_) (fun he _ _ => absurd ?_ hW)
      (fun _ hx n hn => hxH hx n (hrQ.append hn))
    · rw [he]
      simp [List.append_assoc]
    · rw [he]
      exact List.prefix_append _ _

/-- **Activated contents are kept by a write not above the path.** -/
theorem Value.InArlArbContent.write_tuD {root root' x : Value} {W P : PathElems}
    (h : root.InArlArbContent P) (hw : Write root W x root') (hW : ¬ W <+: P) :
    root'.InArlArbContent P := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  have hW₀ : ¬ W <+: Q₀ := fun h' => hW (h'.trans (List.prefix_append _ _))
  obtain ⟨u', hru', hu'⟩ := Write.read_not_below_tuD hw hru hW₀
  refine ⟨Q₀, R, u', rfl, hru', ?_⟩
  rcases hu' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact hu
  · rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
    · obtain ⟨c', rfl⟩ := Write.arb_fwd_tuD hwZ hZ
      exact .inl ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨c', rfl⟩ := Write.arl_fwd_tuD hwZ hZ
      exact .inr ⟨_, _, _, _, _, _, rfl⟩

/-- **The hiding-chain fold of a path is kept by a write not above the path.** -/
theorem Value.InsideFoldedHidingChainAlong.write_tuD {E : Env} {root root' x : Value}
    {W P : PathElems} {α₀ : Lifetime} (h : root.InsideFoldedHidingChainAlong E P α₀)
    (hw : Write root W x root') (hW : ¬ W <+: P) : root'.InsideFoldedHidingChainAlong E P α₀ := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr, hη⟩ := h
  have hW₀ : ¬ W <+: Q := fun h' => hW (h'.trans (List.prefix_append _ _))
  obtain ⟨u', hru', hu'⟩ := Write.read_not_below_tuD hw hr hW₀
  rcases hu' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hru', hη⟩
  · obtain ⟨υs', rfl⟩ := Write.adt_fwd_tuD hwZ hZ
    exact ⟨Q, e, S, T, n, αs, τs, υs', ηs, ζ, φ, rfl, hru', hη⟩

/-- Proof-only (round m9): **the descent along a path `π` from `root` to `v`**: folded spines,
    deep ⊥, activated content and hiding-chain folds at `π ++ S` in `root` are (for the last
    three: imply) the same at `S` in `v`. -/
def Value.MutDescentPk (D : BC.DeclCtx) (root : Value) (π : PathElems) (v : Value) : Prop :=
  (∀ S, root.FoldedSpineAlong (π ++ S) ↔ v.FoldedSpineAlong S) ∧
  (∀ S, root.BelowBotD D (π ++ S) → v.BelowBotD D S) ∧
  (∀ S, root.InArlArbContent (π ++ S) → v.InArlArbContent S) ∧
  (∀ E S a, root.InsideFoldedHidingChainAlong E (π ++ S) a → v.InsideFoldedHidingChainAlong E S a)

/-- One step of the descent: through a spine-transparent child of an uncons head. -/
theorem Value.MutDescentPk.step {f c v : Value} {e : PathElem} {Q : PathElems}
    (h : Value.MutDescentPk D c Q v) (hc : f.childAt e = some c)
    (hsp : ∀ Y, f.FoldedSpineAlong (e :: Y) ↔ c.FoldedSpineAlong Y) (hf : f.UnconsHead) :
    Value.MutDescentPk D f (e :: Q) v :=
  ⟨fun S => (hsp (Q ++ S)).trans (h.1 S), fun S hb => h.2.1 S (hb.uncons hc hsp hf),
    fun S ha => h.2.2.1 S (ha.uncons hc hf), fun E S a hi => h.2.2.2 E S a (hi.uncons hc hf)⟩

/-- **The descent along a mutable place path** (the shape of `Value.LandedAt.ofMutRead`). -/
theorem Value.MutDescentPk.ofMutRead {root v : Value} {π : PathElems} (h : MutRead root π v)
    (hup : root.UnfoldedPath π) (hb : PathElem.bot ∉ π) : Value.MutDescentPk D root π v := by
  induction h with
  | base hP hv =>
      subst hP hv
      exact ⟨fun _ => Iff.rfl, fun _ h => h, fun _ h => h, fun _ _ _ h => h⟩
  | derefBox hv hP _ ih =>
      subst hv hP
      cases hup with
      | nil h => cases h
      | step he hc _ hup' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact Value.MutDescentPk.step (ih hup' (by simpa using hb)) rfl (fun _ => Iff.rfl)
            (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))
  | derefMutBorrow hv hP _ ih =>
      subst hv hP
      cases hup with
      | nil h => cases h
      | step he hc _ hup' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact Value.MutDescentPk.step (ih hup' (by simpa using hb)) rfl (fun _ => Iff.rfl)
            (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))
  | fakeMutLoan hv hP _ ih =>
      subst hv hP
      cases hup with
      | nil h => cases h
      | step he hc _ hup' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact Value.MutDescentPk.step (ih hup' (by simpa using hb)) rfl (fun _ => Iff.rfl)
            (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))
  | resLoan hv hP _ ih =>
      subst hv hP
      cases hup with
      | nil h => cases h
      | step he hc _ hup' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact Value.MutDescentPk.step (ih hup' (by simpa using hb)) rfl (fun _ => Iff.rfl)
            (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))
  | virtualBottom _ hP _ _ =>
      subst hP
      simp at hb
  | fieldTuple hv hg hP _ ih =>
      subst hv hP
      cases hup with
      | nil h => cases h
      | step he hc _ hup' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          simp only [Value.childAt] at hc
          rw [hg] at hc
          cases hc
          exact Value.MutDescentPk.step (ih hup' (by simpa using hb)) (by simp only [Value.childAt]; exact hg)
            (fun Y => by
              simp only [Value.FoldedSpineAlong]
              exact ⟨fun ⟨w, hw, h⟩ => by rw [hg] at hw; cases hw; exact h,
                fun h => ⟨_, hg, h⟩⟩)
            (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))
  | fieldAdt hv hg hP _ ih =>
      subst hv hP
      cases hup with
      | nil h => cases h
      | step he hc hcons hup' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          simp only [Value.childAt] at hc
          rw [hg] at hc
          cases hc
          have ht := hcons rfl rfl
          subst ht
          exact Value.MutDescentPk.step (ih hup' (by simpa using hb)) (by simp only [Value.childAt]; exact hg)
            (fun Y => by
              simp only [Value.FoldedSpineAlong]
              exact ⟨fun ⟨w, hw, h⟩ => by rw [hg] at hw; cases hw; exact h,
                fun h => ⟨_, hg, h⟩⟩)
            (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))


/-- An exposed borrow of `v` is exposed in the root above it. -/
theorem Value.ExposedMB.ofDescent_pk {root v : Value} {π S : PathElems}
    (hd : Value.MutDescentPk D root π v) (h : v.ExposedMB D S) : root.ExposedMB D (π ++ S) :=
  ⟨(hd.1 S).mpr h.1, fun hb => h.2.1 (hd.2.1 S hb), fun ha => h.2.2 (hd.2.2.1 S ha)⟩

/-- A promise landing of a borrow of the root below `π` is one of the borrow in `v`. -/
theorem Value.PromiseLanded.ofDescent_pk {E : Env} {root v w : Value} {π S X : PathElems}
    {τ_p : BC.Ty} {a : Lifetime} (hd : Value.MutDescentPk D root π v)
    (h : Value.PromiseLanded D E root (π ++ S) w τ_p X a) :
    Value.PromiseLanded D E v S w τ_p X a := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (hd.2.2.2 E _ a (by simpa using h)))))


/-- A landing is kept by a write not above the path of a node holding no live reservation
    (round m13; `Value.LandedAt.write_tuD` without its holder residue). -/
theorem Value.LandedAt.writeNH_m13 {E : Env} {root root' x u : Value} {W P : PathElems}
    {α₀ : Lifetime} (h : root.LandedAt D E P α₀) (hw : Write root W x root') (hr : Read root W u)
    (hW : ¬ W <+: P) (hxH : ¬ x.HoldsLiveRes) : root'.LandedAt D E P α₀ := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_tuD hs' (Write.reverse_tuD hw hr)
      fun e Y he => hW ⟨e :: Y, he.symm⟩)
  · exact .inr (.inl (hbb.write_tuD hw hW fun hx => absurd hx hxH))
  · exact .inr (.inr (.inl (harl.write_tuD hw hW)))
  · exact .inr (.inr (.inr (hfc.write_tuD hw hW)))

/-- **`loans_landed` across the write, at a current-frame place, of a node with no landing
    subject and no live reservation**, a value `u` pushed as an anonymous binding (round m13: the
    move-out `⊥` of `Eval-Move`). -/
theorem Env.LoansLanded.writeLeafNH_m13 {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root new x old u : Value} {Q : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hl : Ω.lookup i = some root) (hrd : Read root Q old) (hwr : Write root Q x new)
    (hi : i < Ω.curFrame.bindings.length)
    (hxl : ∀ X a, ¬ x.LandSubjectAt X a) (hxH : ¬ x.HoldsLiveRes)
    (hH : ∀ a, a ∈ (Env.consAnon u (Ω.update i new)).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω.update i new)).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Env.consAnon u (Ω.update i new)) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Env.consAnon u (Ω.update i new)) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r P α₀ hb hlP hc
  cases j with
  | zero => simp at hb
  | succ j =>
      simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
      have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
        rcases hc with hc | ⟨hj, hf⟩
        · exact .inl ((hH α₀).mp hc)
        · refine .inr ⟨?_, hf⟩
          simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons] at hj
          omega
      by_cases hji : j = i
      · subst hji
        rw [hbind, List.getElem?_set_self hlt] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        by_cases hQP : Q <+: P
        · exfalso
          obtain ⟨T, rfl⟩ := hQP
          obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlP
          obtain ⟨w, hrw, hwn⟩ := Read.split hrn
          obtain rfl := Read.det hrw hwr.readback
          exact hxl T α₀ (Value.LandSubjectAt.of_read_tuD hwn hn)
        · have hl₀ : r₀.LandSubjectAt P α₀ :=
            Value.LandSubjectAt.write_tuD hlP (Write.reverse_tuD hwr hrd) hQP
          exact ((h j x' r₀ P α₀ hget hl₀ hc₀).writeNH_m13 hwr hrd hQP hxH).of_chain_kst (hC α₀)
      · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
        exact (h j x' r P α₀ hb hlP hc₀).of_chain_kst (hC α₀)

/-- `Env.LoansLanded.writeLeafNH_m13` from an environment read and write at the place. -/
theorem Env.LoansLanded.writeLeafEnvNH_m13 {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path}
    {x old u : Value} (h : Env.LoansLanded D Γ Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π x Ω₁) (hi : π.pos < Ω.curFrame.bindings.length)
    (hxl : ∀ X a, ¬ x.LandSubjectAt X a) (hxH : ¬ x.HoldsLiveRes)
    (hH : ∀ a, a ∈ (Env.consAnon u Ω₁).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u Ω₁).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Env.consAnon u Ω₁) := by
  obtain ⟨hl, hwr, rfl⟩ := hw
  obtain ⟨hl', hrd⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  exact h.writeLeafNH_m13 hl hrd hwr hi hxl hxH hH hA

/-- **`promise_landed`'s conclusion across a write strictly inside the borrow's content, off the
    subject** (`hZ`: the write at `Z` of the content is not above the subject `X`). -/
theorem Value.PromiseLanded.writeContentNH_m13 {E E' : Env} {root root' w w' x u : Value}
    {S Z X : PathElems} {τ_p : BC.Ty} {a : Lifetime}
    (h : Value.PromiseLanded D E root S w τ_p X a) (hw : Write w Z x w') (hr : Read w Z u)
    (hZ : ¬ Z <+: X) (hxH : ¬ x.HoldsLiveRes)
    (hroot : root.InsideFoldedHidingChainAlong E (S ++ .deref :: X) a →
      root'.InsideFoldedHidingChainAlong E' (S ++ .deref :: X) a) :
    Value.PromiseLanded D E' root' S w' τ_p X a := by
  rcases h with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hfc
  · exact .inl ⟨S₁, S₂, B, rfl, hst.write_tuD hw
      (fun e Y he => hZ ⟨e :: Y ++ S₂, by rw [he]; simp⟩)
      (fun he => absurd ⟨S₂, by rw [← he]⟩ hZ) (fun _ hx => absurd hx hxH)⟩
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD hs
      (Write.reverse_tuD hw hr) fun e Y he => hZ ⟨e :: Y, he.symm⟩))
  · exact .inr (.inr (.inl (hbb.write_tuD hw hZ fun hx => absurd hx hxH)))
  · exact .inr (.inr (.inr (.inl (harl.write_tuD hw hZ))))
  · exact .inr (.inr (.inr (.inr (hroot hfc))))


/-- **`promise_landed` across the write of a leaf at a current-frame place, a value `u` pushed as
    an anonymous binding** (`free`'s `⊥`, the moved-out place of a mutable borrow; round m1). The
    written value `x` reads no mutable borrow, has no hidden landing subject and holds no live
    reservation. In the written binding (current frame: subjects and landing lifetimes hidden):
    * no borrow is below the slot (`x` reads none);
    * a borrow strictly above the slot has `x` written into its content: a subject inside `x` is
      not hidden, any other is the old content's (`Value.PromiseLanded.writeContentNH_m13`);
    * a borrow off the slot is the old root's, with the same content. -/
theorem Env.PromiseLandedInv.writeLeafNH_m13 {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root new x old u : Value} {Q : PathElems} (h : Env.PromiseLandedInv D Γ Ω)
    (hl : Ω.lookup i = some root) (hr : Read root Q old)
    (hw : Write root Q x new) (hi : i < Ω.curFrame.bindings.length) (hxH : ¬ x.HoldsLiveRes)
    (hxmb : ∀ S ℓ α₀ α τ_p_0 τ_p w, ¬ Read x S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hxl : ∀ X a, x.LandSubjectAt X a → a ∉ Ω.hidden)
    (hH : ∀ a, a ∈ (Env.consAnon u (Ω.update i new)).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω.update i new)).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedInv D Γ (Env.consAnon u (Ω.update i new)) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Env.consAnon u (Ω.update i new)) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub hexp hlX ha
  cases j with
  | zero => simp at hb
  | succ j =>
  simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb
  by_cases hji : j ≠ i
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    refine (h j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS ?_ hexp hlX ?_).of_chain (hC a)
    · rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, h'⟩
      · exact .inl (.inl ((hH _).mp hh₀))
      · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
      · refine .inr ⟨?_, h'⟩
        simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons, hcur] at hj
        omega
    · rcases ha with ha | ⟨hj, hf⟩
      · exact .inl ((hH _).mp ha)
      · refine .inr ⟨?_, hf⟩
        simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons, hcur] at hj
        omega
  obtain rfl : j = i := Classical.byContradiction hji
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have hnotout : ¬ (Env.consAnon u (Ω.update j new)).curFrame.bindings.length ≤ j + 1 := by
    simp only [Env.curFrame_consAnon, Env.bindings_consAnon, List.length_cons, hcur]
    omega
  have hsub' : α₀ ∈ Ω.hidden ∨ ∃ c, α = some c ∧ c ∈ Ω.hidden := by
    rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, -⟩
    · exact .inl ((hH _).mp hh₀)
    · exact .inr ⟨c, hc, (hH _).mp hch⟩
    · exact absurd hj hnotout
  have ha' : a ∈ Ω.hidden := by
    rcases ha with ha | ⟨hj, -⟩
    · exact (hH _).mp ha
    · exact absurd hj hnotout
  by_cases hQS : Q <+: S
  · -- below the slot: `x` reads no mutable borrow
    obtain ⟨S', rfl⟩ := hQS
    obtain ⟨m, hm, hmS⟩ := Read.split hrS
    obtain rfl := Read.det hm hw.readback
    exact absurd hmS (hxmb _ _ _ _ _ _ _)
  by_cases hSQ : S <+: Q
  · -- strictly above the slot: `x` written into the borrow's content
    obtain ⟨Z, rfl⟩ := hSQ
    obtain ⟨n₁, out, hr₁, hw₁, hw₂⟩ := Write.split hw
    obtain rfl := Read.det hw₂.readback hrS
    cases Z with
    | nil => exact absurd ⟨[], by simp⟩ hQS
    | cons e Z' =>
    obtain ⟨w₀, rfl, hwZ, rfl⟩ := Write.cons_inv_mutBorrow hw₁
    obtain ⟨n₂, hn₂, hrold⟩ := Read.split hr
    obtain rfl := Read.det hn₂ hr₁
    obtain ⟨c, hc, hrold'⟩ := Read.cons_iff.mp hrold
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    by_cases hZX : Z' <+: X
    · obtain ⟨X', rfl⟩ := hZX
      obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlX
      obtain ⟨m, hrm, hmn⟩ := Read.split hrn
      obtain rfl := Read.det hrm hwZ.readback
      exact absurd ha' (hxl X' a (Value.LandSubjectAt.of_read_tuD hmn hn))
    · have hSlt : ∀ e Y, S ≠ (S ++ .deref :: Z') ++ e :: Y := fun e Y he => by
        have := congrArg List.length he
        simp at this
      have hQS' : ¬ (S ++ .deref :: Z') <+: S := fun hp => by
        have := hp.length_le
        simp only [List.length_append, List.length_cons] at this
        omega
      have hexp₀ : r₀.ExposedMB D S :=
        ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr) hSlt,
          fun hbb => hexp.2.1 (hbb.write_tuD hw hQS' fun hx => absurd hx hxH),
          fun harl => hexp.2.2 (harl.write_tuD hw hQS')⟩
      have hl₀ : w₀.LandSubjectAt X a :=
        Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hrold') hZX
      have hp := h j x' r₀ S ℓ α₀ α τ_p_0 τ_p w₀ X a hget hr₁ (.inl hsub') hexp₀ hl₀
        (.inl ha')
      refine (hp.writeContentNH_m13 hwZ hrold' hZX hxH fun hfc => hfc.write_tuD hw ?_).of_chain (hC a)
      intro hp'
      exact hZX (List.cons_prefix_cons.mp ((List.prefix_append_right_inj S).mp hp')).2
  · -- off the slot: the old root's borrow, with the same content
    have hoff : ∀ Y, ¬ Q <+: S ++ Y := fun Y hp => by
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append S Y) with h' | h'
      · exact hQS h'
      · exact hSQ h'
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hr) hrS hQS
    rcases hn' with rfl | ⟨Z, he, -, -⟩
    swap
    · exact absurd ⟨Z, he.symm⟩ hSQ
    have hexp₀ : r₀.ExposedMB D S :=
      ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr)
          fun e Y he => hQS ⟨e :: Y, he.symm⟩,
        fun hbb => hexp.2.1 (hbb.write_tuD hw hQS fun hx => absurd hx hxH),
        fun harl => hexp.2.2 (harl.write_tuD hw hQS)⟩
    have hp := h j x' r₀ S ℓ α₀ α τ_p_0 τ_p w X a hget hrn' (.inl hsub') hexp₀ hlX (.inl ha')
    refine (?_ : Value.PromiseLanded D Ω new S w τ_p X a).of_chain (hC a)
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr (hp.write_tuD hw (hoff _)))))


/-- `Env.PromiseLandedInv.writeLeaf_pk` from an environment read and write at the place. -/
theorem Env.PromiseLandedInv.writeLeafEnvNH_m13 {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path}
    {x old u : Value} (h : Env.PromiseLandedInv D Γ Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π x Ω₁) (hi : π.pos < Ω.curFrame.bindings.length) (hxH : ¬ x.HoldsLiveRes)
    (hxmb : ∀ S ℓ α₀ α τ_p_0 τ_p w, ¬ Read x S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hxl : ∀ X a, x.LandSubjectAt X a → a ∉ Ω.hidden)
    (hH : ∀ a, a ∈ (Env.consAnon u Ω₁).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u Ω₁).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedInv D Γ (Env.consAnon u Ω₁) := by
  obtain ⟨hl, hwr, rfl⟩ := hw
  obtain ⟨hl', hrd⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  exact h.writeLeafNH_m13 hl hrd hwr hi hxH hxmb hxl hH hA


/-! ### Spine-cutting writes at any binding (round m16) -/

/-- **`loans_landed` across the write of a node no folded spine leaves, with no landing subject of
    its own and no live reservation**, at any binding (round m16: the pinned node of
    Reorg-PinDeadMutableBorrow): the subjects strictly below it are landed (off every spine), the
    others are the old binding's. -/
theorem Env.LoansLanded.updateCut_m16 {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root new x old : Value} {Q : PathElems} (h : Env.LoansLanded D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hrd : Read root Q old) (hwr : Write root Q x new)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxl : ∀ a, ¬ x.LandSubjectAt [] a)
    (hxH : ¬ x.HoldsLiveRes)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r P α₀ hb hlP hc
  have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl ((hH α₀).mp hc)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hQP : Q <+: P
    · obtain ⟨T, rfl⟩ := hQP
      cases T with
      | nil =>
          obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlP
          rw [List.append_nil] at hrn
          obtain rfl := Read.det hrn hwr.readback
          exact absurd hn (hxl α₀)
      | cons e Y =>
          exact .inl fun hs => hxS e Y
            (((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2)
    · have hl₀ : root.LandSubjectAt P α₀ :=
        Value.LandSubjectAt.write_tuD hlP (Write.reverse_tuD hwr hrd) hQP
      exact ((h j x' root P α₀ hget hl₀ hc₀).writeNH_m13 hwr hrd hQP hxH).of_chain_kst (hC α₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hlP hc₀).of_chain_kst (hC α₀)


/-- **The stored-clause twin of `Env.LoansLanded.updateCut_m16`** (round m98I, LL-HS/EC: the same proof for the
    bindings below the current frame). -/
theorem Env.LoansLandedOuter.updateCut_m98I {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root new x old : Value} {Q : PathElems} (h : Env.LoansLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hrd : Read root Q old) (hwr : Write root Q x new)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxl : ∀ a, ¬ x.LandSubjectAt [] a)
    (hxH : ¬ x.HoldsLiveRes)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r P α₀ hb hlP hle hc
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have hc₀ : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen := by
    rcases hc with hc | hf
    · exact .inl ((hH α₀).mp hc)
    · exact .inr hf
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hQP : Q <+: P
    · obtain ⟨T, rfl⟩ := hQP
      cases T with
      | nil =>
          obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlP
          rw [List.append_nil] at hrn
          obtain rfl := Read.det hrn hwr.readback
          exact absurd hn (hxl α₀)
      | cons e Y =>
          exact .inl fun hs => hxS e Y
            (((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2)
    · have hl₀ : root.LandSubjectAt P α₀ :=
        Value.LandSubjectAt.write_tuD hlP (Write.reverse_tuD hwr hrd) hQP
      exact ((h j x' root P α₀ hget hl₀ hle₀ hc₀).writeNH_m13 hwr hrd hQP hxH).of_chain_kst (hC α₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hlP hle₀ hc₀).of_chain_kst (hC α₀)

/-- **`promise_landed` across the write of a node no folded spine leaves**, with no landing
    subject of its own, no live reservation and no mutable-borrow head, at any binding (round m16):
    no borrow below it is exposed; for a borrow above it, a subject below the node is off its
    content's spine and any other is the old content's
    (`Value.PromiseLanded.writeContentNH_m13`); a borrow off the slot is the old one. -/
theorem Env.PromiseLandedInv.updateCut_m16 {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root new x old : Value} {Q : PathElems} (h : Env.PromiseLandedInv D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root Q old) (hw : Write root Q x new)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxl : ∀ a, ¬ x.LandSubjectAt [] a)
    (hxH : ¬ x.HoldsLiveRes)
    (hxm : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedInv D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub hexp hlX ha
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α := by
    rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, h'⟩
    · exact .inl (.inl ((hH _).mp hh₀))
    · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
    · exact .inr ⟨hcur ▸ hj, h'⟩
  have ha₀ : a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a ∉ Γ.frozen) := by
    rcases ha with ha | ⟨hj, hf⟩
    · exact .inl ((hH _).mp ha)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j ≠ i
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub₀ hexp hlX ha₀).of_chain (hC a)
  obtain rfl : j = i := Classical.byContradiction hji
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  subst hb'
  by_cases hQS : Q <+: S
  · -- at or below the slot: `x` is no borrow, and nothing below it is exposed
    exfalso
    obtain ⟨S', rfl⟩ := hQS
    obtain ⟨m, hm, hmS⟩ := Read.split hrS
    obtain rfl := Read.det hm hw.readback
    cases S' with
    | nil => exact hxm _ _ _ _ _ _ (Read.det hmS (.base rfl rfl)).symm
    | cons e Y =>
        exact hxS e Y ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hexp.1).2
  by_cases hSQ : S <+: Q
  · obtain ⟨Z, rfl⟩ := hSQ
    obtain ⟨n₁, out, hr₁, hw₁, hw₂⟩ := Write.split hw
    obtain rfl := Read.det hw₂.readback hrS
    cases Z with
    | nil => exact absurd ⟨[], by simp⟩ hQS
    | cons e Z' =>
    obtain ⟨w₀, rfl, hwZ, rfl⟩ := Write.cons_inv_mutBorrow hw₁
    obtain ⟨n₂, hn₂, hrold⟩ := Read.split hr
    obtain rfl := Read.det hn₂ hr₁
    obtain ⟨c, hc, hrold'⟩ := Read.cons_iff.mp hrold
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    by_cases hZX : Z' <+: X
    · obtain ⟨X', rfl⟩ := hZX
      cases X' with
      | nil =>
          obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlX
          rw [List.append_nil] at hrn
          obtain rfl := Read.det hrn hwZ.readback
          exact absurd hn (hxl a)
      | cons e₁ Y =>
          exact .inr (.inl fun hs => hxS e₁ Y
            ((Value.FoldedSpineAlong.append_iff_tuD hwZ.readback).mp hs).2)
    · have hSlt : ∀ e Y, S ≠ (S ++ .deref :: Z') ++ e :: Y := fun e Y he => by
        have := congrArg List.length he
        simp at this
      have hQS' : ¬ (S ++ .deref :: Z') <+: S := fun hp => by
        have := hp.length_le
        simp only [List.length_append, List.length_cons] at this
        omega
      have hexp₀ : root.ExposedMB D S :=
        ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr) hSlt,
          fun hbb => hexp.2.1 (hbb.write_tuD hw hQS' fun hx => absurd hx hxH),
          fun harl => hexp.2.2 (harl.write_tuD hw hQS')⟩
      have hl₀ : w₀.LandSubjectAt X a :=
        Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hrold') hZX
      have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w₀ X a hget hr₁ hsub₀ hexp₀ hl₀ ha₀
      refine (hp.writeContentNH_m13 hwZ hrold' hZX hxH fun hfc => hfc.write_tuD hw ?_).of_chain
        (hC a)
      intro hp'
      exact hZX (List.cons_prefix_cons.mp ((List.prefix_append_right_inj S).mp hp')).2
  · have hoff : ∀ Y, ¬ Q <+: S ++ Y := fun Y hp => by
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append S Y) with h' | h'
      · exact hQS h'
      · exact hSQ h'
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hr) hrS hQS
    rcases hn' with rfl | ⟨Z, he, -, -⟩
    swap
    · exact absurd ⟨Z, he.symm⟩ hSQ
    have hexp₀ : root.ExposedMB D S :=
      ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr)
          fun e Y he => hQS ⟨e :: Y, he.symm⟩,
        fun hbb => hexp.2.1 (hbb.write_tuD hw hQS fun hx => absurd hx hxH),
        fun harl => hexp.2.2 (harl.write_tuD hw hQS)⟩
    have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w X a hget hrn' hsub₀ hexp₀ hlX ha₀
    refine (?_ : Value.PromiseLanded D Ω new S w τ_p X a).of_chain (hC a)
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr (hp.write_tuD hw (hoff _)))))


/-- **The stored-clause twin of `Env.PromiseLandedInv.updateCut_m16`** (round m98I, LL-HS/EC: the same proof for the
    bindings below the current frame). -/
theorem Env.PromiseLandedOuter.updateCut_m98I {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root new x old : Value} {Q : PathElems} (h : Env.PromiseLandedOuter D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root Q old) (hw : Write root Q x new)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxl : ∀ a, ¬ x.LandSubjectAt [] a)
    (hxH : ¬ x.HoldsLiveRes)
    (hxm : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedOuter D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  intro j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle hsub hexp hlX ha
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α := by
    rcases hsub with (hh₀ | ⟨c, hc, hch⟩) | ⟨hj, h'⟩
    · exact .inl (.inl ((hH _).mp hh₀))
    · exact .inl (.inr ⟨c, hc, (hH _).mp hch⟩)
    · exact .inr ⟨hcur ▸ hj, h'⟩
  have hle₀ : Ω.curFrame.bindings.length ≤ j := hcur ▸ hle
  have ha₀ : a ∈ Ω.hidden ∨ a ∉ Γ.frozen := by
    rcases ha with ha | hf
    · exact .inl ((hH _).mp ha)
    · exact .inr hf
  by_cases hji : j ≠ i
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle₀ hsub₀ hexp hlX ha₀).of_chain (hC a)
  obtain rfl : j = i := Classical.byContradiction hji
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  subst hb'
  by_cases hQS : Q <+: S
  · -- at or below the slot: `x` is no borrow, and nothing below it is exposed
    exfalso
    obtain ⟨S', rfl⟩ := hQS
    obtain ⟨m, hm, hmS⟩ := Read.split hrS
    obtain rfl := Read.det hm hw.readback
    cases S' with
    | nil => exact hxm _ _ _ _ _ _ (Read.det hmS (.base rfl rfl)).symm
    | cons e Y =>
        exact hxS e Y ((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hexp.1).2
  by_cases hSQ : S <+: Q
  · obtain ⟨Z, rfl⟩ := hSQ
    obtain ⟨n₁, out, hr₁, hw₁, hw₂⟩ := Write.split hw
    obtain rfl := Read.det hw₂.readback hrS
    cases Z with
    | nil => exact absurd ⟨[], by simp⟩ hQS
    | cons e Z' =>
    obtain ⟨w₀, rfl, hwZ, rfl⟩ := Write.cons_inv_mutBorrow hw₁
    obtain ⟨n₂, hn₂, hrold⟩ := Read.split hr
    obtain rfl := Read.det hn₂ hr₁
    obtain ⟨c, hc, hrold'⟩ := Read.cons_iff.mp hrold
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    by_cases hZX : Z' <+: X
    · obtain ⟨X', rfl⟩ := hZX
      cases X' with
      | nil =>
          obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hlX
          rw [List.append_nil] at hrn
          obtain rfl := Read.det hrn hwZ.readback
          exact absurd hn (hxl a)
      | cons e₁ Y =>
          exact .inr (.inl fun hs => hxS e₁ Y
            ((Value.FoldedSpineAlong.append_iff_tuD hwZ.readback).mp hs).2)
    · have hSlt : ∀ e Y, S ≠ (S ++ .deref :: Z') ++ e :: Y := fun e Y he => by
        have := congrArg List.length he
        simp at this
      have hQS' : ¬ (S ++ .deref :: Z') <+: S := fun hp => by
        have := hp.length_le
        simp only [List.length_append, List.length_cons] at this
        omega
      have hexp₀ : root.ExposedMB D S :=
        ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr) hSlt,
          fun hbb => hexp.2.1 (hbb.write_tuD hw hQS' fun hx => absurd hx hxH),
          fun harl => hexp.2.2 (harl.write_tuD hw hQS')⟩
      have hl₀ : w₀.LandSubjectAt X a :=
        Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hrold') hZX
      have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w₀ X a hget hr₁ hle₀ hsub₀ hexp₀ hl₀ ha₀
      refine (hp.writeContentNH_m13 hwZ hrold' hZX hxH fun hfc => hfc.write_tuD hw ?_).of_chain
        (hC a)
      intro hp'
      exact hZX (List.cons_prefix_cons.mp ((List.prefix_append_right_inj S).mp hp')).2
  · have hoff : ∀ Y, ¬ Q <+: S ++ Y := fun Y hp => by
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append S Y) with h' | h'
      · exact hQS h'
      · exact hSQ h'
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hr) hrS hQS
    rcases hn' with rfl | ⟨Z, he, -, -⟩
    swap
    · exact absurd ⟨Z, he.symm⟩ hSQ
    have hexp₀ : root.ExposedMB D S :=
      ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr)
          fun e Y he => hQS ⟨e :: Y, he.symm⟩,
        fun hbb => hexp.2.1 (hbb.write_tuD hw hQS fun hx => absurd hx hxH),
        fun harl => hexp.2.2 (harl.write_tuD hw hQS)⟩
    have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w X a hget hrn' hle₀ hsub₀ hexp₀ hlX ha₀
    refine (?_ : Value.PromiseLanded D Ω new S w τ_p X a).of_chain (hC a)
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr (hp.write_tuD hw (hoff _)))))

/-- `Env.LoansLanded.updateCut_m16` and `Env.PromiseLandedInv.updateCut_m16` from an environment
    read and write at the place (round m16). -/
theorem Env.landingKitsCut_m16 {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path} {x old : Value}
    (hll : Env.LoansLanded D Γ Ω) (hpl : Env.PromiseLandedInv D Γ Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π x Ω₁)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxl : ∀ a, ¬ x.LandSubjectAt [] a)
    (hxH : ¬ x.HoldsLiveRes)
    (hxm : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hH : ∀ a, a ∈ Ω₁.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ Ω₁ ∧ Env.PromiseLandedInv D Γ Ω₁ := by
  obtain ⟨hl, hwr, rfl⟩ := hw
  obtain ⟨hl', hrd⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  exact ⟨hll.updateCut_m16 hget hrd hwr hxS hxl hxH hH hA,
    hpl.updateCut_m16 hget hrd hwr hxS hxl hxH hxm hH hA⟩

/-- A leaf (no child) leaves no folded spine, holds no live reservation and has no landing
    subject when it is no loan (round m16). -/
theorem Value.leafCut_m16 {x : Value} (hc : ∀ e, x.childAt e = none)
    (hxl : ∀ a, ¬ x.LandSubjectAt [] a) (hxH : ¬ x.HoldsLiveRes) :
    (∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) ∧ (∀ a, ¬ x.LandSubjectAt [] a) ∧ ¬ x.HoldsLiveRes := by
  refine ⟨fun e Y hs => ?_, hxl, hxH⟩
  have h := (Value.foldedSpineAlong_cons_iff.mp hs).2
  obtain ⟨c, hc', -⟩ := h
  rw [hc e] at hc'
  cases hc'

/-- `Env.LoansLandedOuter.updateCut_m98I` and `Env.PromiseLandedOuter.updateCut_m98I` from an
    environment read and write at the place (round m98I; stored-clause twin of
    `Env.landingKitsCut_m16`). -/
theorem Env.landingOuterCut_m98I {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path} {x old : Value}
    (hll : Env.LoansLandedOuter D Γ Ω) (hpl : Env.PromiseLandedOuter D Γ Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π x Ω₁)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxl : ∀ a, ¬ x.LandSubjectAt [] a)
    (hxH : ¬ x.HoldsLiveRes)
    (hxm : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hH : ∀ a, a ∈ Ω₁.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ Ω₁ ∧ Env.PromiseLandedOuter D Γ Ω₁ := by
  obtain ⟨hl, hwr, rfl⟩ := hw
  obtain ⟨hl', hrd⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  simp only at hr₀
  subst hr₀
  exact ⟨hll.updateCut_m98I hget hrd hwr hxS hxl hxH hH hA,
    hpl.updateCut_m98I hget hrd hwr hxS hxl hxH hxm hH hA⟩

/-- **The stored landing clauses across a spine-cutting write** at an environment place, from a
    `sim_inv` source (round m98I; replaces the old-kit hub `Env.SimInvariant.kitsCut_m16`, which read
    the current-frame clauses through the temporary bridge). -/
theorem Env.SimInvariant.outerCut_m98I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {π : Path}
    {x old : Value} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π x Ω₁)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxl : ∀ a, ¬ x.LandSubjectAt [] a)
    (hxH : ¬ x.HoldsLiveRes)
    (hxm : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hH : ∀ a, a ∈ Ω₁.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω₁) ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω₁) := by
  have h := Env.landingOuterCut_m98I
    (by simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter)
    (by simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter) hr hw hxS hxl hxH hxm hH hA
  exact ⟨by simpa only [Env.consAnonList_nil] using h.1,
    by simpa only [Env.consAnonList_nil] using h.2⟩

/-- A literal is a spine-cutting leaf (round m16). -/
theorem Value.lit_cut_m16 {q : Option (SymbolicId × Bool)} {l : Literal} :
    (∀ e Y, ¬ (Value.lit q l).FoldedSpineAlong (e :: Y)) ∧
      (∀ a, ¬ (Value.lit q l).LandSubjectAt [] a) ∧ ¬ (Value.lit q l).HoldsLiveRes :=
  Value.leafCut_m16 (fun e => by cases e <;> rfl) (fun a hx => by
    rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
    · cases h
    · cases h
    · cases h
    · simp [Value.SoftNode] at h) id

/-- A shared borrow is a spine-cutting leaf (round m17: the view refinements of
    `DirectRefine.initial_preserves` and `DirectRefine.current_preserves` rewrite one). -/
theorem Value.shrBorrow_cut_m17 {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime}
    {τ : BC.Ty} :
    (∀ e Y, ¬ (Value.shrBorrow ℓ α₀ τ₀ α τ).FoldedSpineAlong (e :: Y)) ∧
      (∀ a, ¬ (Value.shrBorrow ℓ α₀ τ₀ α τ).LandSubjectAt [] a) ∧
      ¬ (Value.shrBorrow ℓ α₀ τ₀ α τ).HoldsLiveRes :=
  Value.leafCut_m16 (fun e => by cases e <;> rfl) (fun a hx => by
    rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
    · cases h
    · cases h
    · cases h
    · simp [Value.SoftNode] at h) id

end BorrowCheck.LLBCA

end

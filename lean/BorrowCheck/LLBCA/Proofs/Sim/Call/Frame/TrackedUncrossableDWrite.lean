module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3DResidue

@[expose] public section

/-! # P3D, the value-level transports across a write (proof layer)

Round 35 (`reports/bc3-w1-r35.md`), design R27.36 §2.4 and §4. The deep crossability
(`Value.CrossableD`) and the landing (`Value.LandedAt`) of `Environment/DeepBot.lean` read a
value along a few paths only: a typing anchor's position and the structural walk
(`Value.StructAtD`) from it. A write elsewhere keeps them.

* `Value.setChildTuD`, `Write.cons_tuD`: a write below a node is a write in one child, the node
  otherwise kept; `Write.reverse_tuD`: a write is undone by writing the old node back.
* `Value.StructAtD.write_tuD`, `Value.FoldedSpineAlong.write_tuD`, `Value.TypeAnchor.write_tuD`,
  `Value.BelowBotD.write_tuD`, `Value.InArlArbContent.write_tuD`: the walk, the spines, the
  anchors, the deep ⊥ and the activated contents are kept by a write that is not strictly above
  (resp. not above) the positions they read. -/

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
  | fieldTuple hv hi hp ho hw' | fieldAdt hv hi hp ho hw' =>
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
  | cyclicResLoan | box | adt | fnPtr =>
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
  | fnPtr | ifThenElse => simp [Value.childAt] at hl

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
  | cyclicResBorrow | cyclicResLoan | box | adt | fnPtr | ifThenElse =>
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
  | tuple vs | adt _ _ _ _ _ vs =>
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
    type-only steps read at `n` in the landing reading: no conditional child (`tyIte`) and no held
    live reservation (`tyResLoan`, `Value.HoldsLiveRes`). -/
def Value.HeadKeptTuD (lt : Bool) (n x : Value) : Prop :=
  (lt = true → n.childAt .ifThenElse = none → x.childAt .ifThenElse = none) ∧
  (lt = true → ¬ n.HoldsLiveRes → ¬ x.HoldsLiveRes)

/-- A node keeps its own head. -/
theorem Value.HeadKeptTuD.refl (lt : Bool) (n : Value) : Value.HeadKeptTuD lt n n :=
  ⟨fun _ => id, fun _ => id⟩

/-- In the crossing reading the head is never read. -/
theorem Value.HeadKeptTuD.crossing (n x : Value) : Value.HeadKeptTuD false n x :=
  ⟨fun hl => absurd hl Bool.false_ne_true, fun hl => absurd hl Bool.false_ne_true⟩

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
  | adt | fnPtr | ifThenElse =>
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
    (hW : W ≠ []) (hxH : x.HoldsLiveRes → ∀ n, Read v W n → n.HoldsLiveRes) :
    Value.HeadKeptTuD lt v v' :=
  ⟨fun _ => Write.childAt_ite_none_tuD hw hW,
    fun _ h h' => h (Write.holdsLiveRes_back hw hxH h')⟩

/-- The node at the end of a write keeps the head of a node strictly above, or is `x`. -/
theorem Write.headKept_end_tuD {lt : Bool} {v x v' : Value} {W : PathElems}
    (hw : Write v W x v') (hxH : x.HoldsLiveRes → ∀ n, Read v W n → n.HoldsLiveRes)
    (hx : W = [] → Value.HeadKeptTuD lt v x) : Value.HeadKeptTuD lt v v' := by
  cases W with
  | nil =>
      obtain rfl : v' = x := by cases hw with | base _ ho => exact ho | _ => contradiction
      exact hx rfl
  | cons e W => exact Write.headKept_tuD hw (List.cons_ne_nil e W) hxH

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
  | @tyIte v₀ s τ₀ τ₁ A₀ A₁ P hlt hnone _ _ ih₀ ih₁ =>
      refine .tyIte hlt ?_ (ih₀ hw hW hx hxH) (ih₁ hw hW hx hxH)
      refine (Write.headKept_end_tuD hw (hxH hlt) fun hW₀ => ?_).1 hlt hnone
      subst hW₀
      cases P with
      | nil => exact hx rfl v₀ (.base rfl rfl)
      | cons e Y => exact absurd rfl (hW e Y)
  | botBelow hlt => exact .botBelow hlt
  | tyMutLoan hlt _ ih => exact .tyMutLoan hlt (ih hw hW hx hxH)
  | tyShrLoan hlt _ ih => exact .tyShrLoan hlt (ih hw hW hx hxH)
  | tyMutLoanE _ ih => exact .tyMutLoanE (ih hw hW hx hxH)
  | tyShrLoanE _ ih => exact .tyShrLoanE (ih hw hW hx hxH)
  | @tyResLoan v₀ α τ_p τ_c β τ_f u P hlt hres _ ih =>
      refine .tyResLoan hlt ((Write.headKept_end_tuD hw (hxH hlt) fun hW₀ => ?_).2 hlt hres)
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
  | fieldTuple _ _ hp | fieldAdt _ _ hp => cases hp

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

/-- **A typing anchor is kept by any write not above it**: `Value.TypeAnchor.write_tuD` when the
    written node holds a live reservation only if the replaced one does, the open obligation
    `Env.P3DTransportOpen.anchorHolder` otherwise (F2′ under fix T). -/
theorem Value.TypeAnchor.write_res_tuD {root root' x n v : Value} {W Q : PathElems}
    {τ : BC.Ty} (h : root.TypeAnchor D Q v τ) (hw : Write root W x root') (hr : Read root W n)
    (hW : ¬ W <+: Q) :
    ∃ v', root'.TypeAnchor D Q v' τ ∧ (v' = v ∨ ∃ Z, W = Q ++ Z ∧ Z ≠ [] ∧ Write v Z x v') := by
  by_cases hxn : x.HoldsLiveRes → n.HoldsLiveRes
  · exact h.write_tuD hw hW fun hx m hm => Read.det hr hm ▸ hxn hx
  · have hx : x.HoldsLiveRes := Classical.byContradiction fun h' => hxn fun h'' => absurd h'' h'
    exact Env.P3DTransportOpen.residue_TODO
      (.anchorHolder h hw hr hW hx fun hn => hxn fun _ => hn)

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

/-- **Deep below ⊥ is kept by any write not above the path**: `Value.BelowBotD.write_tuD` when the
    written node holds a live reservation only if the replaced one does, the open obligation
    `Env.P3DTransportOpen.writeHolder` otherwise (fix T). -/
theorem Value.BelowBotD.write_res_tuD {root root' x n : Value} {W S : PathElems}
    (h : root.BelowBotD D S) (hw : Write root W x root') (hr : Read root W n) (hW : ¬ W <+: S) :
    root'.BelowBotD D S := by
  by_cases hxn : x.HoldsLiveRes → n.HoldsLiveRes
  · exact h.write_tuD hw hW fun hx m hm => Read.det hr hm ▸ hxn hx
  · have hx : x.HoldsLiveRes := Classical.byContradiction fun h' => hxn fun h'' => absurd h'' h'
    exact Env.P3DTransportOpen.residue_TODO
      (.writeHolder h hw hr hW hx fun hn => hxn fun _ => hn)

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

/-- **Landing is kept by a write not above the path** (`hr`: the replaced node). -/
theorem Value.LandedAt.write_tuD {E : Env} {root root' x u : Value} {W P : PathElems}
    {α₀ : Lifetime} (h : root.LandedAt D E P α₀) (hw : Write root W x root') (hr : Read root W u)
    (hW : ¬ W <+: P) : root'.LandedAt D E P α₀ := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_tuD hs' (Write.reverse_tuD hw hr)
      fun e Y he => hW ⟨e :: Y, he.symm⟩)
  · exact .inr (.inl (hbb.write_res_tuD hw hr hW))
  · exact .inr (.inr (.inl (harl.write_tuD hw hW)))
  · exact .inr (.inr (.inr (hfc.write_tuD hw hW)))

/-- **The walk reads the node at each position it passes**: a walk through `A ++ B` continues
    from the node at `A` along `B`. -/
theorem Value.StructAtD.split_tuD {lt : Bool} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt v τ P u) :
    ∀ {A B : PathElems} {n : Value}, P = A ++ B → Read v A n →
      ∃ τ', Value.StructAtD D lt n τ' B u := by
  induction h with
  | nil =>
      intro A B n hP hr
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hP.symm
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨_, .nil⟩
  | tyIte _ _ _ _ ih₀ _ => exact fun hP hr => ih₀ hP hr
  | botBelow hlt => exact fun _ _ => ⟨_, .botBelow hlt⟩
  | tyMutLoan _ _ ih => exact fun hP hr => ih hP hr
  | tyShrLoan _ _ ih => exact fun hP hr => ih hP hr
  | tyMutLoanE _ ih => exact fun hP hr => ih hP hr
  | tyShrLoanE _ ih => exact fun hP hr => ih hP hr
  | tyResLoan _ _ _ ih => exact fun hP hr => ih hP hr
  | resLoanCur hlt h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .resLoanCur (α' := none) (τ_p := u) (β' := none) (τ_f := u) hlt h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr rfl)
  | resBorrow hlt h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .resBorrow (α' := none) (β := none) (τ_f := u) hlt h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr rfl)
  | ite h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .ite h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr rfl)
  | vIte h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .vIte h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr rfl)
  | vLoan hc hsp hres h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .vLoan hc hsp hres h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr hc)
  | box h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .box h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr rfl)
  | mutBorrow h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .mutBorrow (β := none) (τ_p := u) h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr rfl)
  | tuple hw hτ h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .tuple hw hτ h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr hw)
  | cons hw hυ h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .cons (τs := []) hw hυ h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr hw)
  | adt hT hw hτ h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .adt hT hw hτ h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr hw)

/-! ### Crossability across a write -/

/-- **Crossability pulls back across a write** (`hr`: the replaced node), unless the write is at or
    above the witness's anchor, or strictly inside its crossing walk (the second disjunct, which
    the caller excludes from the shape of the new node). The crossed borrow is read before the
    write with the same head. (Fix T: the anchor's not-below-⊥ is pulled back when the written
    node holds a live reservation only if the replaced one does, `hxH`.) -/
theorem Value.CrossableD.write_back_tuD {root root' x u : Value} {W S : PathElems}
    (hw : Write root W x root') (hr : Read root W u) (hc : root'.CrossableD D S)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hm : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hxH : x.HoldsLiveRes → u.HoldsLiveRes := by intro h; simp [Value.HoldsLiveRes] at h) :
    (root.CrossableD D S ∧ ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀)) ∨
    ∃ (Q : PathElems) (v : Value) (τ : BC.Ty) (R P₂ : PathElems) (A : BC.Ty),
      S = Q ++ R ∧ root'.TypeAnchor D Q v τ ∧
      Value.StructAtD D false v τ (R ++ .deref :: P₂) (.bot A) ∧
      (W <+: Q ∨ ∃ Z e Y, W = Q ++ Z ∧ R ++ .deref :: P₂ = Z ++ e :: Y) := by
  obtain ⟨Q, v, τ, R, P₂, A, rfl, hanc, hnd, hst⟩ := hc
  by_cases hbad : W <+: Q ∨ ∃ Z e Y, W = Q ++ Z ∧ R ++ .deref :: P₂ = Z ++ e :: Y
  · exact .inr ⟨Q, v, τ, R, P₂, A, rfl, hanc, hst, hbad⟩
  have hWQ : ¬ W <+: Q := fun h => hbad (.inl h)
  have hin : ¬ ∃ Z e Y, W = Q ++ Z ∧ R ++ .deref :: P₂ = Z ++ e :: Y := fun h => hbad (.inr h)
  refine .inl ?_
  have hwr := Write.reverse_tuD hw hr
  obtain ⟨v₀, hanc₀, hv₀⟩ := hanc.write_res_tuD hwr hw.readback hWQ
  have hst₀ : Value.StructAtD D false v₀ τ (R ++ .deref :: P₂) (.bot A) := by
    rcases hv₀ with rfl | ⟨Z, hWZ, -, hwZ⟩
    · exact hst
    · exact hst.write_tuD hwZ (fun e Y he => hin ⟨Z, e, Y, hWZ, he⟩)
        (fun _ _ _ => Value.HeadKeptTuD.crossing _ _) (fun hl => absurd hl Bool.false_ne_true)
  have hnd₀ : ¬ root.BelowBotD D Q := fun hb =>
    hnd (hb.write_tuD hw hWQ fun hx n hn => Read.det hr hn ▸ hxH hx)
  have hWS : ¬ W <+: Q ++ R := by
    intro h'
    obtain ⟨Z, rfl, ⟨T, rfl⟩, -⟩ := List.prefix_append_cases_tuD h' hWQ
    cases T with
    | nil => exact hin ⟨Z, .deref, P₂, rfl, by simp⟩
    | cons t T => exact hin ⟨Z, t, T ++ .deref :: P₂, rfl, by simp⟩
  obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hwr hm hWS
  refine ⟨⟨Q, v₀, τ, R, P₂, A, rfl, hanc₀, hnd₀, hst₀⟩, ?_⟩
  rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact ⟨w, hrn'⟩
  · obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
    exact ⟨w₀, hrn'⟩

/-! ### Writes of a dead-end node

A *dead end* is a node that no folded spine and no crossing walk passes (`hxS`, `hxW`): a `⊥`, a
killed or pinned borrow, a loan. Then no typing anchor lies strictly below it either. -/

/-- No folded spine enters a `⊥` value node. -/
theorem Value.not_foldedSpineAlong_bot_tuD {v : Value} {Y : PathElems} :
    ¬ v.FoldedSpineAlong (.bot :: Y) := by
  intro h
  obtain ⟨hs, -⟩ := Value.foldedSpineAlong_cons_iff.mp h
  cases v with
  | resLoan res => cases res with | false | true => simp [Value.FoldedSpineAlong] at hs
  | bot o τ => cases o with | none | some => simp [Value.FoldedSpineAlong] at hs
  | shrLoan vis => cases vis with | false | true => simp [Value.FoldedSpineAlong] at hs
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt
  | fnPtr | ifThenElse => simp [Value.FoldedSpineAlong] at hs

/-- A folded spine has no `.bot` step. -/
theorem Value.FoldedSpineAlong.bot_not_mem_tuD : ∀ {P : PathElems} {v : Value},
    v.FoldedSpineAlong P → PathElem.bot ∉ P
  | [], _, _ => List.not_mem_nil
  | e :: P, v, h => by
      obtain ⟨hs, c, -, hP⟩ := Value.foldedSpineAlong_cons_iff.mp h
      have he : e ≠ .bot := by
        rintro rfl
        exact Value.not_foldedSpineAlong_bot_tuD (Y := []) hs
      simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm he, Value.FoldedSpineAlong.bot_not_mem_tuD hP⟩

/-- No folded spine passes a node whose children are all entered by `.bot`. -/
theorem Value.not_foldedSpineAlong_of_childAt_tuD {x : Value}
    (hxc : ∀ e c, x.childAt e = some c → e = .bot) {e : PathElem} {Y : PathElems} :
    ¬ x.FoldedSpineAlong (e :: Y) := by
  intro h
  obtain ⟨-, c, hc, -⟩ := Value.foldedSpineAlong_cons_iff.mp h
  obtain rfl := hxc e c hc
  exact Value.not_foldedSpineAlong_bot_tuD h

/-- A crossing walk at a node whose children are all entered by `.bot` does not leave it (its
    type-only steps keep the node). -/
theorem Value.StructAtD.nil_of_childAt_tuD {x : Value}
    (hxc : ∀ e c, x.childAt e = some c → e = .bot) {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D false v τ P u) (hv : v = x) : P = [] := by
  induction h with
  | nil => rfl
  | tyIte hlt => exact absurd hlt Bool.false_ne_true
  | botBelow hlt => exact absurd hlt Bool.false_ne_true
  | tyMutLoan hlt => exact absurd hlt Bool.false_ne_true
  | tyShrLoan hlt => exact absurd hlt Bool.false_ne_true
  | tyMutLoanE _ ih => exact ih hv
  | tyShrLoanE _ ih => exact ih hv
  | tyResLoan hlt => exact absurd hlt Bool.false_ne_true
  | resLoanCur hlt => exact absurd hlt Bool.false_ne_true
  | resBorrow hlt => exact absurd hlt Bool.false_ne_true
  | ite =>
      subst hv
      exact absurd (hxc .ifThenElse _ rfl) (by simp)
  | vIte =>
      subst hv
      exact absurd (hxc .ifThenElse _ rfl) (by simp)
  | vLoan hl =>
      subst hv
      exact absurd (hxc .loan _ hl) (by simp)
  | box =>
      subst hv
      exact absurd (hxc .deref _ rfl) (by simp)
  | mutBorrow =>
      subst hv
      exact absurd (hxc .deref _ rfl) (by simp)
  | tuple hw =>
      subst hv
      exact absurd (hxc (.field _) _ hw) (by simp)
  | cons hw =>
      subst hv
      exact absurd (hxc (.field _) _ hw) (by simp)
  | adt _ hw =>
      subst hv
      exact absurd (hxc (.field _) _ hw) (by simp)

/-- No crossing walk passes a node whose children are all entered by `.bot`. -/
theorem Value.StructAtD.not_of_childAt_tuD {x : Value}
    (hxc : ∀ e c, x.childAt e = some c → e = .bot) {τ u : BC.Ty} {e : PathElem}
    {Y : PathElems} : ¬ Value.StructAtD D false x τ (e :: Y) u := fun h =>
  List.cons_ne_nil e Y (Value.StructAtD.nil_of_childAt_tuD hxc h rfl)

/-- **A typing anchor's position is on a folded spine.** -/
theorem Value.TypeAnchor.spine_tuD {root v : Value} {Q : PathElems} {τ : BC.Ty}
    (h : root.TypeAnchor D Q v τ) : root.FoldedSpineAlong Q := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, -, -⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, -⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, -⟩
  · refine (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hsp, ?_⟩
    obtain ⟨n', hrn, hrest⟩ := Read.split hrQ
    obtain rfl := Read.det hrn hrK
    obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrest
    exact ⟨c, hc, trivial⟩
  · exact (Value.FoldedSpineAlong.append_iff_tuD hrB).mpr ⟨hsp, trivial⟩
  · exact (Value.FoldedSpineAlong.append_iff_tuD hrL).mpr ⟨hsp, hcs⟩

/-- **A node no folded spine passes is at most a typing anchor's own position**, never strictly
    above it. -/
theorem Value.TypeAnchor.eq_of_deadEnd_tuD {root x v : Value} {W Q : PathElems} {τ : BC.Ty}
    (h : root.TypeAnchor D Q v τ) (hrx : Read root W x)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hWQ : W <+: Q) : W = Q := by
  obtain ⟨T, rfl⟩ := hWQ
  cases T with
  | nil => simp
  | cons e Y =>
      exact absurd ((Value.FoldedSpineAlong.append_iff_tuD hrx).mp h.spine_tuD).2 (hxS e Y)

/-- **Crossability pulls back across the write of a dead end** (a node no folded spine and no
    crossing walk passes), with the crossed borrow's head (fix N: the `∅` layers read no node). -/
theorem Value.CrossableD.write_back_deadEnd_tuD {root root' x u : Value} {W S : PathElems}
    (hw : Write root W x root') (hr : Read root W u)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ τ e Y A, ¬ Value.StructAtD D false x τ (e :: Y) A) (hc : root'.CrossableD D S)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hm : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    root.CrossableD D S ∧ ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := by
  rcases Value.CrossableD.write_back_tuD hw hr hc hm
      (fun h => absurd h (Value.not_holdsLiveRes_of_noSpine_tuD hxS)) with
    h | ⟨Q, v, τ, R, P₂, A, -, hanc, hst, hbad⟩
  · exact h
  · exfalso
    have hrx := hw.readback
    rcases hbad with hWQ | ⟨Z, e, Y, rfl, hZ⟩
    · obtain rfl := hanc.eq_of_deadEnd_tuD hrx hxS hWQ
      obtain ⟨-, -, hrQ, -⟩ := hanc
      obtain rfl := Read.det hrQ hrx
      cases R with
      | nil => exact hxW _ _ _ _ hst
      | cons r R => exact hxW _ _ _ _ hst
    · obtain ⟨-, -, hrQ, -⟩ := hanc
      obtain ⟨n, hrn, hrest⟩ := Read.split hrx
      obtain rfl := Read.det hrn hrQ
      obtain ⟨τ', hst'⟩ := hst.split_tuD hZ hrest
      exact hxW _ _ _ _ hst'

/-- **A loan after the write of a dead end that is not a loan** is landed (below the dead end,
    off every spine), or was a loan before whose landing carries over. -/
theorem Value.LoanAt.write_back_deadEnd_tuD {E : Env} {root root' x u : Value}
    {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W u)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (h : root'.LoanAt P α₀) :
    root'.LandedAt D E P α₀ ∨
      (root.LoanAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀)) := by
  by_cases hWP : W <+: P
  · left
    obtain ⟨T, rfl⟩ := hWP
    cases T with
    | nil =>
        obtain ⟨n, hrn, hn⟩ := h.split_tuD
        rw [List.append_nil] at hrn
        obtain rfl := Read.det hrn hw.readback
        exact absurd hn (hxL α₀)
    | cons e Y =>
        exact .inl fun hs => hxS e Y (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)
  · exact .inr ⟨h.write_tuD (Write.reverse_tuD hw hr) hWP, fun hl => hl.write_tuD hw hr hWP⟩

/-- **A hard loan after the write of a dead end that is not a loan** (F6″ subjects): as
    `Value.LoanAt.write_back_deadEnd_tuD`; a dead end is no live reservation. -/
theorem Value.HardLoanAt.write_back_deadEnd_tuD {E : Env} {root root' x u : Value}
    {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W u)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (h : root'.HardLoanAt P α₀) :
    root'.LandedAt D E P α₀ ∨
      (root.HardLoanAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀)) := by
  by_cases hWP : W <+: P
  · left
    obtain ⟨T, rfl⟩ := hWP
    cases T with
    | nil =>
        obtain ⟨n, hrn, hn⟩ := h.split_tuD
        rw [List.append_nil] at hrn
        obtain rfl := Read.det hrn hw.readback
        exact absurd hn (Value.not_hardLoanAt_tuD hxL (Value.not_isLiveRes_of_noSpine_tuD hxS) α₀)
    | cons e Y =>
        exact .inl fun hs => hxS e Y (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)
  · exact .inr ⟨h.write_tuD (Write.reverse_tuD hw hr) hWP, fun hl => hl.write_tuD hw hr hWP⟩

/-- **A landing subject after the write of a dead end that is neither a hard loan nor a soft
    node** (K11″ D5, the soft twin of `Value.HardLoanAt.write_back_deadEnd_tuD`). -/
theorem Value.LandSubjectAt.write_back_deadEnd_tuD {E : Env} {root root' x u : Value}
    {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W u)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hxs : ∀ α, ¬ x.SoftNode α) (h : root'.LandSubjectAt P α₀) :
    root'.LandedAt D E P α₀ ∨
      (root.LandSubjectAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀)) := by
  rcases h with h | h
  · rcases h.write_back_deadEnd_tuD (E := E) hw hr hxS hxL with h' | ⟨h₀, hl⟩
    · exact .inl h'
    · exact .inr ⟨.inl h₀, hl⟩
  · by_cases hWP : W <+: P
    · left
      obtain ⟨T, rfl⟩ := hWP
      cases T with
      | nil =>
          obtain ⟨n, hrn, hn⟩ := Value.softLoanAt_iff.mp h
          rw [List.append_nil] at hrn
          obtain rfl := Read.det hrn hw.readback
          exact absurd hn (hxs α₀)
      | cons e Y =>
          exact .inl fun hs => hxS e Y
            (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)
    · exact .inr ⟨Value.LandSubjectAt.write_tuD (.inr h) (Write.reverse_tuD hw hr) hWP,
        fun hl => hl.write_tuD hw hr hWP⟩

/-! ### Environment forms -/

/-- A write reads the node it replaces. -/
theorem Write.read_source_tuD {v x v' : Value} {W : PathElems} (hw : Write v W x v') :
    ∃ u, Read v W u := by
  obtain ⟨u, -, hr, -, -⟩ := Write.split (π₀ := W) (π₁ := []) (by rw [List.append_nil]; exact hw)
  exact ⟨u, hr⟩

/-- **P3D across the update of one binding**, given the value-level pull-back of its crossable
    tracked borrows (`hTU`) and push-forward of its loans' landing (`hLL`). -/
theorem Env.P3D.update_tuD {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {b : Binder}
    {root out : Value} (h : Env.P3D D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hTU : ∀ (k : Nat) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.TrackedAtD L Φ k α₀ α → out.CrossableD D S →
      ∃ (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
        (τ₁ τ₂ : BC.Ty) (w₀ : Value), Read root S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧
        Env.TrackedAtD L Φ k α₀' α' ∧ root.CrossableD D S₀)
    (hLL : ∀ (k : Nat) (P : PathElems) (α₀ : Lifetime), out.HardLoanAt P α₀ → α₀ ∉ Φ k →
      out.LandedAt D Ω P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
        root.HardLoanAt P₀ α₀' ∧ α₀' ∉ Φ k ∧ (root.LandedAt D Ω P₀ α₀' → out.LandedAt D Ω P α₀))
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] (Ω.update i out)))
    (hLLs : ∀ (k : Nat) (P : PathElems) (α₀ : Lifetime), out.SoftLoanAt P α₀ → α₀ ∉ Φ k →
      out.LandedAt D Ω P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
        root.LandSubjectAt P₀ α₀' ∧ α₀' ∉ Φ k ∧
          (root.LandedAt D Ω P₀ α₀' → out.LandedAt D Ω P α₀) :=
      fun _ _ _ hs _ => .inl (Env.P3DTransportOpen.residue_TODO (.softTransport hs))) :
    Env.P3D D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hoff := Call.EnvWrite.outOffset_eq hew
  have hbs := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨h.1.of_pointwise hoff ?_, h.2.of_pointwise hoff ?_⟩
  · intro k j x v' _ hb S ℓ α₀ α τ_p_0 τ_p w hr htr hcr
    rw [hbs] at hb
    by_cases hj : j = i
    · subst hj
      rw [List.getElem?_set_self hlt] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hr₀, htr₀, hcr₀⟩ := hTU k S ℓ α₀ α τ_p_0 τ_p w hr htr hcr
      exact ⟨root, S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hget, hr₀, htr₀, hcr₀⟩
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
      exact ⟨v', S, ℓ, α₀, α, τ_p_0, τ_p, w, hb, hr, htr, hcr⟩
  · intro k j x v' _ hb P α₀ hl' hn
    rw [hbs] at hb
    by_cases hj : j = i
    · subst hj
      rw [List.getElem?_set_self hlt] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hLL' : out.LandedAt D Ω P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
          root.LandSubjectAt P₀ α₀' ∧ α₀' ∉ Φ k ∧
            (root.LandedAt D Ω P₀ α₀' → out.LandedAt D Ω P α₀) := by
        rcases hl' with hh | hs
        · rcases hLL k P α₀ hh hn with hL | ⟨P₀, α₀', hl₀, hn₀, hlift⟩
          · exact .inl hL
          · exact .inr ⟨P₀, α₀', .inl hl₀, hn₀, hlift⟩
        · exact hLLs k P α₀ hs hn
      rcases hLL' with hL | ⟨P₀, α₀', hl₀, hn₀, hlift⟩
      · exact .inl (hL.of_chain_kst (hC 0 α₀))
      · exact .inr ⟨root, P₀, α₀', hget, hl₀, hn₀, fun h₀ => (hlift h₀).of_chain_kst (hC 0 α₀)⟩
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
      exact .inr ⟨v', P, α₀, hb, hl', hn, fun h₀ => h₀.of_chain_kst (hC 0 α₀)⟩

/-- **P3D across the write of a dead end that is not a loan** at a binding (the `⊥`-wraps, the
    End phase's kill, keep and cyclic steps). -/
theorem Env.P3D.update_deadEnd_tuD {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {b : Binder} {root out x : Value} {W : PathElems} (h : Env.P3D D L Φ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ τ e Y A, ¬ Value.StructAtD D false x τ (e :: Y) A) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] (Ω.update i out)))
    (hxs : ∀ α, ¬ x.SoftNode α := by intro _ h; simp [Value.SoftNode] at h) :
    Env.P3D D L Φ (Ω.update i out) := by
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  refine h.update_tuD hget (fun k S ℓ α₀ α τ_p_0 τ_p w hm htr hcr => ?_)
    (fun k P α₀ hl hn => ?_) hC (fun k P α₀ hs hn => ?_)
  · obtain ⟨hcr₀, w₀, hm₀⟩ := Value.CrossableD.write_back_deadEnd_tuD hw hr hxS hxW hcr hm
    exact ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hm₀, htr, hcr₀⟩
  · rcases Value.HardLoanAt.write_back_deadEnd_tuD hw hr hxS hxL hl with hL | ⟨hl₀, hlift⟩
    · exact .inl hL
    · exact .inr ⟨P, α₀, hl₀, hn, hlift⟩
  · rcases Value.LandSubjectAt.write_back_deadEnd_tuD hw hr hxS hxL hxs (.inr hs) with
      hL | ⟨hl₀, hlift⟩
    · exact .inl hL
    · exact .inr ⟨P, α₀, hl₀, hn, hlift⟩

/-- **P3D across an environment write of a dead end that is not a loan.** -/
theorem Env.P3D.envWrite_deadEnd_tuD {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.P3D D L Φ Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ τ e Y A, ¬ Value.StructAtD D false x τ (e :: Y) A) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω'))
    (hxs : ∀ α, ¬ x.SoftNode α := by intro _ h; simp [Value.SoftNode] at h) :
    Env.P3D D L Φ Ω' := by
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      exact h.update_deadEnd_tuD hget hwr hxS hxW hxL hC hxs

/-- A `⊥` value node is a dead end. -/
theorem Value.bot_deadEnd_tuD {o : Option Value} {τ : BC.Ty} :
    ∀ e c, (Value.bot o τ).childAt e = some c → e = .bot := by
  intro e c hc
  cases o with
  | none =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | some u => cases e with
    | bot => rfl
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- A `⊥` value node is not a loan. -/
theorem Value.bot_not_loanAt_tuD {o : Option Value} {τ : BC.Ty} (α : Lifetime) :
    ¬ (Value.bot o τ).LoanAt [] α := by
  rintro (⟨vis, ℓ, a, τ_f, τs, hr⟩ | ⟨a, v, τ_f, τs, hr⟩)
  · cases Read.det hr (.base rfl rfl)
  · cases Read.det hr (.base rfl rfl)

/-- **P3D across a `⊥` insertion** (the wrap of the fold pass and of the post-phase walk; the
    twin of `Env.TrackedUncrossable.envWrite_bot`). -/
theorem Env.P3D.envWrite_bot {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {o : Option Value} {τ_b : BC.Ty} (h : Env.P3D D L Φ Ω)
    (hw : EnvWrite Ω π (.bot o τ_b) Ω')
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω')) : Env.P3D D L Φ Ω' :=
  h.envWrite_deadEnd_tuD hw (fun _ _ => Value.not_foldedSpineAlong_of_childAt_tuD
    Value.bot_deadEnd_tuD) (fun _ _ _ _ => Value.StructAtD.not_of_childAt_tuD Value.bot_deadEnd_tuD)
    Value.bot_not_loanAt_tuD hC

/-- **A write keeping the hidden lifetimes and the folds keeps the anchor chains at every depth**
    (the `⊥`-wraps with content, the view changes, the pins). -/
theorem Env.ChainSubTuD.iterate_of_envWrite {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hh : new.hidden = old.hidden)
    (hf : new.folds = old.folds) (k : Nat) :
    Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') := by
  rcases Call.EnvWrite.iterate_outFrames_offset hr hw k with he | ⟨π', -, -, hr', hw'⟩
  · rw [he]
    exact fun _ _ h => h
  · refine Env.ChainSubTuD.of_perm (fun a => ?_) fun p =>
      (EnvWrite.anchors_iff_of_folds hw' hr' hf p).symm
    rw [EnvWrite.hidden_eq hw' hr' hh]

end BorrowCheck.LLBCA

end

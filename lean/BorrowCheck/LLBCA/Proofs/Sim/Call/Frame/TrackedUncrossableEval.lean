module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableCore
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport

@[expose] public section

/-! # P3 across the Eval-layer steps (proof layer)

Round 19, `reports/bc3-w1-r19.md` part 2. Standalone P3 (`Env.TrackedUncrossable`) transports
for the step kinds of the Eval-layer producers that only give a `FrameTransport`, prepared for the
`PreparedReorgFrameResult`/`OutcomeFrame` threading:
* `Env.TrackedUncrossable.of_cyclicSetsEq` (Reorg-EnlargeCyclicSets, `Env.CyclicSetsEq`): P3
  reads nothing the sets of the cyclic values change. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ### Up to the sets of the cyclic values -/

/-- Box/borrow paths are those of the erased value. -/
theorem Value.boxBorrowAlong_eraseCyclicSets :
    ∀ (P : PathElems) (v : Value), v.eraseCyclicSets.BoxBorrowAlong P ↔ v.BoxBorrowAlong P
  | [], _ => Iff.rfl
  | e :: P, v => by
    cases v with
    | box w =>
        cases e with
        | deref =>
            simpa [Value.eraseCyclicSets, Value.BoxBorrowAlong] using
              Value.boxBorrowAlong_eraseCyclicSets P w
        | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.eraseCyclicSets, Value.BoxBorrowAlong]
    | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
        cases e with
        | deref =>
            simpa [Value.eraseCyclicSets, Value.BoxBorrowAlong] using
              Value.boxBorrowAlong_eraseCyclicSets P w
        | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.eraseCyclicSets, Value.BoxBorrowAlong]
    | tuple vs =>
        cases e with
        | field i =>
            simp only [Value.eraseCyclicSets, Value.BoxBorrowAlong,
              Values.eraseCyclicSets_eq_map, List.getElem?_map]
            cases vs[i]? with
            | none => simp
            | some u =>
                simpa using Value.boxBorrowAlong_eraseCyclicSets P u
        | deref | loan | bot | var | cycle | ifThenElse =>
            simp [Value.eraseCyclicSets, Value.BoxBorrowAlong]
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets, Value.BoxBorrowAlong]
        | some u => simp [Value.eraseCyclicSets, Value.BoxBorrowAlong]
    | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
    | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | adt
    | variants | fnPtr | ifThenElse =>
        simp [Value.eraseCyclicSets, Value.BoxBorrowAlong]

/-- Box/borrow/conditional paths (F2) are those of the erased value. -/
theorem Value.boxBorrowIteAlong_eraseCyclicSets :
    ∀ (P : PathElems) (v : Value), v.eraseCyclicSets.BoxBorrowIteAlong P ↔ v.BoxBorrowIteAlong P
  | [], _ => Iff.rfl
  | e :: P, v => by
    cases v with
    | box w =>
        cases e with
        | deref =>
            simpa [Value.eraseCyclicSets, Value.BoxBorrowIteAlong] using
              Value.boxBorrowIteAlong_eraseCyclicSets P w
        | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.eraseCyclicSets, Value.BoxBorrowIteAlong]
    | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
        cases e with
        | deref =>
            simpa [Value.eraseCyclicSets, Value.BoxBorrowIteAlong] using
              Value.boxBorrowIteAlong_eraseCyclicSets P w
        | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.eraseCyclicSets, Value.BoxBorrowIteAlong]
    | tuple vs =>
        cases e with
        | field i =>
            simp only [Value.eraseCyclicSets, Value.BoxBorrowIteAlong,
              Values.eraseCyclicSets_eq_map, List.getElem?_map]
            cases vs[i]? with
            | none => simp
            | some u =>
                simpa using Value.boxBorrowIteAlong_eraseCyclicSets P u
        | deref | loan | bot | var | cycle | ifThenElse =>
            simp [Value.eraseCyclicSets, Value.BoxBorrowIteAlong]
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets, Value.BoxBorrowIteAlong]
        | some u => simp [Value.eraseCyclicSets, Value.BoxBorrowIteAlong]
    | ifThenElse _ _ w =>
        cases e with
        | ifThenElse =>
            simpa [Value.eraseCyclicSets, Value.BoxBorrowIteAlong] using
              Value.boxBorrowIteAlong_eraseCyclicSets P w
        | deref | loan | bot | var | cycle | field _ =>
            simp [Value.eraseCyclicSets, Value.BoxBorrowIteAlong]
    | fakeMutLoan _ w | shrLoan _ _ _ w | activatedResLoan _ _ _ _ _ w
    | activatedResBorrow _ _ _ _ w =>
        cases e with
        | loan =>
            simpa [Value.eraseCyclicSets, Value.BoxBorrowIteAlong] using
              Value.boxBorrowIteAlong_eraseCyclicSets P w
        | deref | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.eraseCyclicSets, Value.BoxBorrowIteAlong]
    | resLoan res _ _ _ _ w =>
        cases res with
        | true =>
            cases e with
            | loan =>
                simpa [Value.eraseCyclicSets, Value.BoxBorrowIteAlong] using
                  Value.boxBorrowIteAlong_eraseCyclicSets P w
            | deref | bot | var | cycle | field _ | ifThenElse =>
                simp [Value.eraseCyclicSets, Value.BoxBorrowIteAlong]
        | false => simp [Value.eraseCyclicSets, Value.BoxBorrowIteAlong]
    | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
    | adt | variants | fnPtr =>
        simp [Value.eraseCyclicSets, Value.BoxBorrowIteAlong]

/-- Folded spines are those of the erased value. -/
theorem Value.foldedSpineAlong_eraseCyclicSets :
    ∀ (P : PathElems) (v : Value), v.eraseCyclicSets.FoldedSpineAlong P ↔ v.FoldedSpineAlong P
  | [], _ => Iff.rfl
  | e :: P, v => by
    cases v with
    | box w | mutBorrow _ _ _ _ _ w =>
        cases e with
        | deref =>
            simpa [Value.eraseCyclicSets, Value.FoldedSpineAlong] using
              Value.foldedSpineAlong_eraseCyclicSets P w
        | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.eraseCyclicSets, Value.FoldedSpineAlong]
    | fakeMutLoan _ w | shrLoan _ _ _ w | activatedResLoan _ _ _ _ _ w
    | activatedResBorrow _ _ _ _ w =>
        cases e with
        | loan =>
            simpa [Value.eraseCyclicSets, Value.FoldedSpineAlong] using
              Value.foldedSpineAlong_eraseCyclicSets P w
        | deref | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.eraseCyclicSets, Value.FoldedSpineAlong]
    | resLoan res _ _ _ _ w =>
        cases res with
        | true =>
            cases e with
            | loan =>
                simpa [Value.eraseCyclicSets, Value.FoldedSpineAlong] using
                  Value.foldedSpineAlong_eraseCyclicSets P w
            | deref | bot | var | cycle | field _ | ifThenElse =>
                simp [Value.eraseCyclicSets, Value.FoldedSpineAlong]
        | false => simp [Value.eraseCyclicSets, Value.FoldedSpineAlong]
    | ifThenElse _ _ w =>
        cases e with
        | ifThenElse =>
            simpa [Value.eraseCyclicSets, Value.FoldedSpineAlong] using
              Value.foldedSpineAlong_eraseCyclicSets P w
        | deref | loan | bot | var | cycle | field _ =>
            simp [Value.eraseCyclicSets, Value.FoldedSpineAlong]
    | tuple vs | adt _ _ _ _ _ vs | variants _ _ _ vs =>
        cases e with
        | field i =>
            simp only [Value.eraseCyclicSets, Value.FoldedSpineAlong,
              Values.eraseCyclicSets_eq_map, List.getElem?_map]
            cases vs[i]? with
            | none => simp
            | some u =>
                simpa using Value.foldedSpineAlong_eraseCyclicSets P u
        | deref | loan | bot | var | cycle | ifThenElse =>
            simp [Value.eraseCyclicSets, Value.FoldedSpineAlong]
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets, Value.FoldedSpineAlong]
        | some u => simp [Value.eraseCyclicSets, Value.FoldedSpineAlong]
    | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
    | fnPtr =>
        simp [Value.eraseCyclicSets, Value.FoldedSpineAlong]

/-- **Wrap-crossability transfers between two roots with the same erasure.** -/
theorem Value.WrapCrossableAt.of_eraseCyclicSets_eq {root root' : Value} {S : PathElems}
    (he : root.eraseCyclicSets = root'.eraseCyclicSets) (h : root'.WrapCrossableAt D S) :
    root.WrapCrossableAt D S := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vs', ηs, ζ, φ, k, hk, R, P₂, rfl, hQ, hrK, hB, hT⟩ := h
  have hrK' := hrK.eraseCyclicSets
  rw [← he] at hrK'
  obtain ⟨K, hK, hKe⟩ := Read.of_eraseCyclicSets hrK'
  cases K with
  | adt T₀ n₀ cons h τs₀ vs ηs₀ ζ₀ φ₀ =>
      simp only [Value.eraseCyclicSets, Value.adt.injEq] at hKe
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hvs, rfl, rfl, rfl⟩ := hKe
      rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at hvs
      have hlen : vs.length = vs'.length := by
        simpa using (congrArg List.length hvs).symm
      have hk₀ : k < vs.length := hlen ▸ hk
      have hvk : vs'[k].eraseCyclicSets = vs[k].eraseCyclicSets := by
        have h₁ := congrArg (fun l => l[k]?) hvs
        simp only [List.getElem?_map, List.getElem?_eq_getElem hk,
          List.getElem?_eq_getElem hk₀, Option.map_some, Option.some.injEq] at h₁
        exact h₁
      refine ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk₀, R, P₂, rfl, ?_, hK, ?_, hT⟩
      · rw [← Value.foldedSpineAlong_eraseCyclicSets, he, Value.foldedSpineAlong_eraseCyclicSets]
        exact hQ
      · rw [← Value.boxBorrowIteAlong_eraseCyclicSets, ← hvk, Value.boxBorrowIteAlong_eraseCyclicSets]
        exact hB
  | bot o τ => cases o with | none | some _ => simp [Value.eraseCyclicSets] at hKe
  | _ => simp [Value.eraseCyclicSets] at hKe

theorem Env.CyclicSetsEq.iterate_outFrames_tu {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω')
    (k : Nat) : Env.CyclicSetsEq (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' with
  | zero => exact h
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      exact ih h.outFrames

/-- **P3 up to the sets of the cyclic values** (Reorg-EnlargeCyclicSets, `Env.CyclicSetsEq`):
    the bindings, the mutable borrows read in them and their wrap-crossability are those of the
    erased environment. -/
theorem Env.TrackedUncrossable.of_cyclicSetsEq {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (hP3 : Env.TrackedUncrossable D L Φ Ω) (h : Env.CyclicSetsEq Ω Ω') :
    Env.TrackedUncrossable D L Φ Ω' := by
  intro d π x root' ℓ α₀ α τ_p_0 τ_p w' ho hb hr htr hcr
  have hd := h.iterate_outFrames_tu d
  unfold Env.CyclicSetsEq at hd
  have hlen : ∀ Ω₀ : Env,
      Ω₀.eraseCyclicSets.curFrame.bindings.length = Ω₀.curFrame.bindings.length := by
    intro Ω₀
    rw [Env.eraseCyclicSets_curFrame, Env.eraseCyclicSets_bindings, List.length_map]
  have ho' : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hlen, hd, hlen]
    exact ho
  have hb' := congrArg (fun E : Env => E.bindings[π.pos]?) hd
  simp only [Env.eraseCyclicSets_bindings, List.getElem?_map, hb, Option.map_some] at hb'
  obtain ⟨⟨b₀, root⟩, hb₀, he⟩ := Option.map_eq_some_iff.mp hb'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, hre⟩ := he
  have hr' := hr.eraseCyclicSets
  rw [← hre] at hr'
  obtain ⟨r, hr₀, hre'⟩ := Read.of_eraseCyclicSets hr'
  cases r with
  | mutBorrow ℓ' α₀' α' τ₁ τ₂ w =>
      simp only [Value.eraseCyclicSets, Value.mutBorrow.injEq] at hre'
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := hre'
      exact hP3 d π x root ℓ α₀ α τ_p_0 τ_p w ho' hb₀ hr₀ htr
        (Value.WrapCrossableAt.of_eraseCyclicSets_eq hre hcr)
  | bot o τ => cases o with | none | some _ => simp [Value.eraseCyclicSets] at hre'
  | _ => simp [Value.eraseCyclicSets] at hre'

/-! ### Across the insertion of a spine-only node -/

/-- `childAt` read off a one-step read. -/
theorem Value.childAt_of_read_single {v c : Value} {e : PathElem} (h : Read v [e] c) :
    v.childAt e = some c := by
  obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp h
  rw [Read.det hr (.base rfl rfl)]
  exact hc'

/-- **Folded spines pull back across the insertion of a spine-only node** `k` above the node `n`
    at `P` (`k`'s only spine step is `e₀`, into `n`): a spine of the target either passes through
    `k` (then deleting the step `e₀` gives a spine of the source) or does not, and is one of the
    source. -/
theorem Write.foldedSpineAlong_insert_back {n k : Value} {e₀ : PathElem}
    (hkS : ∀ e Y, k.FoldedSpineAlong (e :: Y) → e = e₀ ∧ n.FoldedSpineAlong Y) :
    ∀ (P : PathElems) {v v' : Value} {Y : PathElems}, Write v P k v' → Read v P n →
      v'.FoldedSpineAlong Y →
      (∃ T, Y = P ++ e₀ :: T ∧ v.FoldedSpineAlong (P ++ T)) ∨
        ((∀ T, Y ≠ P ++ e₀ :: T) ∧ v.FoldedSpineAlong Y)
  | [], v, v', Y, hw, hr, h => by
      have hv' : v' = k := by
        cases hw with
        | base _ ho => exact ho
        | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse => simp_all
      have hn : n = v := Read.det hr (.base rfl rfl)
      subst hv' hn
      cases Y with
      | nil => exact .inr ⟨fun T hT => by simp at hT, trivial⟩
      | cons e Y =>
          obtain ⟨rfl, hY⟩ := hkS e Y h
          exact .inl ⟨Y, by simp, by simpa using hY⟩
  | e₁ :: P₁, v, v', Y, hw, hr, h => by
      obtain ⟨v₁, v₁', hv₁, hw₁, hwe⟩ := Write.split (π₀ := [e₁]) (π₁ := P₁) hw
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      have hcv : v.childAt e₁ = some v₁ := Value.childAt_of_read_single hv₁
      rw [hcv] at hc₁
      cases hc₁
      cases Y with
      | nil => exact .inr ⟨fun T hT => by simp at hT, trivial⟩
      | cons e Y' =>
          obtain ⟨hs', c', hc', hY'⟩ := Value.foldedSpineAlong_cons_iff.mp h
          have hs : v.FoldedSpineAlong [e] := (hw.foldedSpineAlong_single e).mp hs'
          by_cases he : e = e₁
          · subst he
            have hc'' : v'.childAt e = some v₁' := Value.childAt_of_read_single hwe.readback
            rw [hc''] at hc'
            cases hc'
            rcases Write.foldedSpineAlong_insert_back hkS P₁ hw₁ hr₁ hY' with
              ⟨T, rfl, hT⟩ | ⟨hne, hT⟩
            · exact .inl ⟨T, rfl, Value.foldedSpineAlong_cons_iff.mpr ⟨hs, v₁, hcv, hT⟩⟩
            · refine .inr ⟨fun T hT' => hne T ?_, Value.foldedSpineAlong_cons_iff.mpr
                ⟨hs, v₁, hcv, hT⟩⟩
              simpa using hT'
          · have hd : PathElems.Disjoint (e₁ :: P₁) [e] := by
              constructor
              · rintro ⟨T, hT⟩
                simp only [List.cons_append, List.cons.injEq] at hT
                exact he hT.1.symm
              · rintro ⟨T, hT⟩
                simp only [List.cons_append, List.cons.injEq] at hT
                exact he hT.1
            have hrc : Read v [e] c' :=
              (Write.read_disjoint_value hw hd).mp (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩)
            refine .inr ⟨fun T hT => ?_, Value.foldedSpineAlong_cons_iff.mpr
              ⟨hs, c', Value.childAt_of_read_single hrc, hY'⟩⟩
            simp only [List.cons_append, List.cons.injEq] at hT
            exact he hT.1

/-- A write strictly below a node keeps its single box/borrow/conditional steps (round 26). -/
theorem Write.boxBorrowIteAlong_single {v x v' : Value} {e₁ : PathElem} {P : PathElems}
    (hw : Write v (e₁ :: P) x v') (e : PathElem) :
    v'.BoxBorrowIteAlong [e] ↔ v.BoxBorrowIteAlong [e] := by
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
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.BoxBorrowIteAlong]
  | fieldTuple hv hi hp ho hw' =>
      subst_vars
      cases e with
      | field j => exact hlen _ _ j _
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.BoxBorrowIteAlong]
  | base | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | activatedResLoan | cyclicResLoan
  | fieldAdt | fieldVariants | ifThenElse =>
      subst_vars
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse =>
          simp_all [Value.BoxBorrowIteAlong]

/-- **Box/borrow/conditional paths pull back across the insertion of a node** `k` above the node
    `n` at `P` whose only box/borrow/conditional step is `e₀`, into `n` (round 26, M3a: the
    hidden wrap's `SL`). -/
theorem Write.boxBorrowIteAlong_insert_back {n k : Value} {e₀ : PathElem}
    (hkB : ∀ e Y, k.BoxBorrowIteAlong (e :: Y) → e = e₀ ∧ n.BoxBorrowIteAlong Y) :
    ∀ (P : PathElems) {v v' : Value} {Y : PathElems}, Write v P k v' → Read v P n →
      v'.BoxBorrowIteAlong Y →
      (∃ T, Y = P ++ e₀ :: T ∧ v.BoxBorrowIteAlong (P ++ T) ∧ ∃ Z, k.BoxBorrowIteAlong (e₀ :: Z)) ∨
        ((∀ T, Y ≠ P ++ e₀ :: T) ∧ v.BoxBorrowIteAlong Y)
  | [], v, v', Y, hw, hr, h => by
      have hv' : v' = k := by
        cases hw with
        | base _ ho => exact ho
        | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
        | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan
        | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse => simp_all
      have hn : n = v := Read.det hr (.base rfl rfl)
      subst hv' hn
      cases Y with
      | nil => exact .inr ⟨fun T hT => by simp at hT, trivial⟩
      | cons e Y =>
          obtain ⟨rfl, hY⟩ := hkB e Y h
          exact .inl ⟨Y, by simp, by simpa using hY, Y, h⟩
  | e₁ :: P₁, v, v', Y, hw, hr, h => by
      obtain ⟨v₁, v₁', hv₁, hw₁, hwe⟩ := Write.split (π₀ := [e₁]) (π₁ := P₁) hw
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      have hcv : v.childAt e₁ = some v₁ := Value.childAt_of_read_single hv₁
      rw [hcv] at hc₁
      cases hc₁
      cases Y with
      | nil => exact .inr ⟨fun T hT => by simp at hT, trivial⟩
      | cons e Y' =>
          obtain ⟨hs', c', hc', hY'⟩ := Value.boxBorrowIteAlong_cons_iff.mp h
          have hs : v.BoxBorrowIteAlong [e] := (hw.boxBorrowIteAlong_single e).mp hs'
          by_cases he : e = e₁
          · subst he
            have hc'' : v'.childAt e = some v₁' := Value.childAt_of_read_single hwe.readback
            rw [hc''] at hc'
            cases hc'
            rcases Write.boxBorrowIteAlong_insert_back hkB P₁ hw₁ hr₁ hY' with
              ⟨T, rfl, hT, hZ⟩ | ⟨hne, hT⟩
            · exact .inl ⟨T, rfl, Value.boxBorrowIteAlong_cons_iff.mpr ⟨hs, v₁, hcv, hT⟩, hZ⟩
            · refine .inr ⟨fun T hT' => hne T ?_, Value.boxBorrowIteAlong_cons_iff.mpr
                ⟨hs, v₁, hcv, hT⟩⟩
              simpa using hT'
          · have hd : PathElems.Disjoint (e₁ :: P₁) [e] := by
              constructor
              · rintro ⟨T, hT⟩
                simp only [List.cons_append, List.cons.injEq] at hT
                exact he hT.1.symm
              · rintro ⟨T, hT⟩
                simp only [List.cons_append, List.cons.injEq] at hT
                exact he hT.1
            have hrc : Read v [e] c' :=
              (Write.read_disjoint_value hw hd).mp (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩)
            refine .inr ⟨fun T hT => ?_, Value.boxBorrowIteAlong_cons_iff.mpr
              ⟨hs, c', Value.childAt_of_read_single hrc, hY'⟩⟩
            simp only [List.cons_append, List.cons.injEq] at hT
            exact he hT.1

/-- **Wrap-crossability pulls back across the insertion of a spine-only node** `k` above `n` at
    `P` (`k` has the single child `n`, at `e₀`; folded spines pass `k` only through `e₀`; no
    box/borrow path passes `k`; `k` is not an ADT value). A crossable path through `k` is
    crossable in the source with the step `e₀` deleted; any other one is crossable in the source
    as it is. -/
theorem Value.WrapCrossableAt.insert_back {v v' n k : Value} {P S : PathElems} {e₀ : PathElem}
    (hw : Write v P k v') (hr : Read v P n) (hk0 : k.childAt e₀ = some n)
    (hk : ∀ e c, k.childAt e = some c → e = e₀ ∧ c = n)
    (hkS : ∀ e Y, k.FoldedSpineAlong (e :: Y) → e = e₀ ∧ n.FoldedSpineAlong Y)
    (hkB : ∀ e Y, k.BoxBorrowIteAlong (e :: Y) → e = e₀ ∧ n.BoxBorrowIteAlong Y ∧
      e₀ ≠ .deref ∧ ∀ T, PathElems.toBCI (e₀ :: T) = PathElems.toBCI T)
    (hkA : ∀ T m b h τs vs ηs ζ φ, k ≠ .adt T m b h τs vs ηs ζ φ)
    (hcr : v'.WrapCrossableAt D S) :
    (∃ T, S = P ++ e₀ :: T ∧ v.WrapCrossableAt D (P ++ T)) ∨
      ((∀ T, S ≠ P ++ e₀ :: T) ∧ v.WrapCrossableAt D S) := by
  obtain ⟨Q, Tn, m, αs, θ₀, τs, vs', ηs, ζ, φ, kk, hkk, R, P₂, rfl, hQ, hrK, hB, hT⟩ := hcr
  rcases Write.read_back_insert hw hk hr hrK with ⟨rfl, hK⟩ | ⟨T, rfl, hrK₀⟩ |
      ⟨hnp, K₀, hrK₀, hKe⟩
  · exact absurd hK.symm (hkA _ _ _ _ _ _ _ _ _)
  · rcases Write.foldedSpineAlong_insert_back hkS P hw hr hQ with ⟨T', hT', hs⟩ | ⟨hne, -⟩
    · have hTT : T = T' := by
        have h₁ := List.append_cancel_left hT'
        simp only [List.cons.injEq] at h₁
        exact h₁.2
      subst hTT
      refine .inl ⟨T ++ .field kk :: R, by simp, ?_⟩
      exact ⟨P ++ T, Tn, m, αs, θ₀, τs, vs', ηs, ζ, φ, kk, hkk, R, P₂, by simp, hs, hrK₀, hB, hT⟩
    · exact absurd rfl (hne T)
  · have hsQ : v.FoldedSpineAlong Q := by
      rcases Write.foldedSpineAlong_insert_back hkS P hw hr hQ with ⟨T', rfl, -⟩ | ⟨-, hs⟩
      · exact absurd ⟨e₀ :: T', rfl⟩ hnp
      · exact hs
    rcases hKe with rfl | ⟨X, hX, rfl, hwX⟩
    · refine .inr ⟨fun T hS => ?_, ⟨Q, Tn, m, αs, θ₀, τs, vs', ηs, ζ, φ, kk, hkk, R, P₂, rfl, hsQ,
        hrK₀, hB, hT⟩⟩
      /- `P` and `Q` are both prefixes of the path, and `P` does not extend `Q`: `Q` is above `P`,
         and the read value at `Q` is kept by the write of `k` below it, so `k` would be the
         node `n` it replaces, its own child -/
      have hQP : Q <+: P := by
        rcases List.prefix_or_prefix_of_prefix (l₁ := Q) (l₂ := P) ⟨_, hS⟩
          (List.prefix_append P (e₀ :: T)) with h | h
        · exact h
        · exact absurd h hnp
      obtain ⟨X, rfl⟩ := hQP
      obtain ⟨A, A', hA, hwX, hwQ⟩ := Write.split hw
      obtain rfl := Read.det hA hrK₀
      obtain rfl := Read.det hwQ.readback hrK
      obtain ⟨m, hm, hmX⟩ := Read.split hr
      obtain rfl := Read.det hm hA
      have hkn : k = n := Read.det hwX.readback hmX
      subst hkn
      have hlt := Value.sizeOf_childAt hk0
      omega
    · obtain ⟨j, σ₀, σ', X', vs₀, rfl, hK₀, hσ₀, hvs, hwσ⟩ := Write.adt_back hwX hX rfl
      subst hK₀ hvs
      have hk₀ : kk < vs₀.length := by simpa using hkk
      by_cases hj : j = kk
      · subst hj
        have hσ : vs₀[j] = σ₀ := (List.getElem?_eq_some_iff.mp hσ₀).2
        have hB' : (vs₀.set j σ')[j] = σ' := by simp
        rw [hB'] at hB
        have hrσ : Read σ₀ X' n := by
          obtain ⟨m₀, hm₀, hm₀X⟩ := Read.split hr
          obtain rfl := Read.det hm₀ hrK₀
          obtain ⟨c₀, hc₀, hrc₀⟩ := Read.cons_iff.mp hm₀X
          simp only [Value.childAt, hσ₀, Option.some.injEq] at hc₀
          subst hc₀
          exact hrc₀
        rcases Write.boxBorrowIteAlong_insert_back (fun e Y h => ⟨(hkB e Y h).1, (hkB e Y h).2.1⟩)
            X' hwσ hrσ hB with ⟨T₀, hY, hT₀, Z, hZ⟩ | ⟨hne, hB₀⟩
        · obtain ⟨-, -, he₀, hbc⟩ := hkB _ _ hZ
          rcases List.append_eq_append_iff.mp hY with ⟨a', hX', ha'⟩ | ⟨c', hR, hc'⟩
          · cases a' with
            | nil =>
                simp only [List.nil_append, List.cons.injEq] at ha'
                exact absurd ha'.1.symm he₀
            | cons d a'' =>
                simp only [List.cons_append, List.cons.injEq] at ha'
                obtain ⟨hd, rfl⟩ := ha'
                subst hd
                subst hX'
                have hbcE : PathElems.toBCI (R ++ .deref :: (a'' ++ T₀)) =
                    PathElems.toBCI (R ++ .deref :: (a'' ++ e₀ :: T₀)) := by
                  simp only [PathElems.toBCI_append, PathElems.toBCI, hbc]
                refine .inr ⟨fun T hS => ?_, ⟨Q, Tn, m, αs, θ₀, τs, vs₀, ηs, ζ, φ, j, hk₀, R,
                  a'' ++ T₀, rfl, hsQ, hrK₀, hσ ▸ (by simpa using hT₀),
                  fun T_d hTd hk' => hbcE ▸ hT T_d hTd hk'⟩⟩
                have hl := congrArg List.length hS
                simp only [List.length_append, List.length_cons] at hl
                omega
          · cases c' with
            | nil =>
                simp only [List.nil_append, List.cons.injEq] at hc'
                exact absurd hc'.1 he₀
            | cons d c'' =>
                simp only [List.cons_append, List.cons.injEq] at hc'
                obtain ⟨hd, rfl⟩ := hc'
                subst hd
                subst hR
                have hbcE : PathElems.toBCI ((X' ++ c'') ++ .deref :: P₂) =
                    PathElems.toBCI ((X' ++ e₀ :: c'') ++ .deref :: P₂) := by
                  simp only [PathElems.toBCI_append, PathElems.toBCI, hbc]
                refine .inl ⟨c'', by simp, ⟨Q, Tn, m, αs, θ₀, τs, vs₀, ηs, ζ, φ, j, hk₀, X' ++ c'',
                  P₂, by simp, hsQ, hrK₀, hσ ▸ (by simpa using hT₀),
                  fun T_d hTd hk' => hbcE ▸ hT T_d hTd hk'⟩⟩
        · refine .inr ⟨fun T hS => ?_, ⟨Q, Tn, m, αs, θ₀, τs, vs₀, ηs, ζ, φ, j, hk₀, R, P₂, rfl,
            hsQ, hrK₀, hσ ▸ hB₀, hT⟩⟩
          simp only [List.append_assoc, List.cons_append] at hS
          have h₁ := List.append_cancel_left hS
          simp only [List.cons.injEq, true_and] at h₁
          exact hne (T ++ .deref :: P₂) (by rw [h₁]; simp)
      · have hB' : (vs₀.set j σ')[kk]'(by simpa using hkk) = vs₀[kk] :=
          List.getElem_set_ne hj _
        refine .inr ⟨fun T hS => ?_, ⟨Q, Tn, m, αs, θ₀, τs, vs₀, ηs, ζ, φ, kk, hk₀, R, P₂, rfl, hsQ,
          hrK₀, hB' ▸ hB, hT⟩⟩
        simp only [List.append_assoc, List.cons_append] at hS
        have h₁ := List.append_cancel_left hS
        simp only [List.cons.injEq, PathElem.field.injEq] at h₁
        exact hj h₁.1.symm

/-- **A mutable borrow pulls back across the insertion of a spine-only node** (with the same
    path shift as `Value.WrapCrossableAt.insert_back`), keeping its fields. -/
theorem Write.mutBorrow_insert_back {v v' n k : Value} {P S : PathElems} {e₀ : PathElem}
    (hw : Write v P k v') (hr : Read v P n)
    (hk : ∀ e c, k.childAt e = some c → e = e₀ ∧ c = n)
    (hkM : ∀ ℓ α₀ α τ_p_0 τ_p w, k ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hrd : Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    (∃ T, S = P ++ e₀ :: T ∧ Read v (P ++ T) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) ∨
      ((∀ T, S ≠ P ++ e₀ :: T) ∧ ∃ w, Read v S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) := by
  rcases Write.read_back_insert hw hk hr hrd with ⟨-, hK⟩ | ⟨T, rfl, hT⟩ | ⟨hnp, x, hx, hxe⟩
  · exact absurd hK.symm (hkM _ _ _ _ _ _)
  · exact .inl ⟨T, rfl, hT⟩
  · refine .inr ⟨fun T hS => hnp ⟨e₀ :: T, hS.symm⟩, ?_⟩
    rcases hxe with rfl | ⟨X, hX, -, hwX⟩
    · exact ⟨w', hx⟩
    · obtain ⟨w₀, rfl⟩ := Write.mutBorrow_back hwX hX rfl
      exact ⟨w₀, hx⟩

/-- **P3 across the insertion of a spine-only node** at an environment path (the shared
    reborrow's hidden wrap `v_a ↦ SL(false, ℓ, β, v_a)`, `Env.TrackedUncrossable.hiddenWrap`). -/
theorem Env.TrackedUncrossable.envWrite_insertT {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {n k : Value} {e₀ : PathElem} (hP3 : Env.TrackedUncrossable D L Φ Ω)
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π k Ω') (hk0 : k.childAt e₀ = some n)
    (hk : ∀ e c, k.childAt e = some c → e = e₀ ∧ c = n)
    (hkS : ∀ e Y, k.FoldedSpineAlong (e :: Y) → e = e₀ ∧ n.FoldedSpineAlong Y)
    (hkB : ∀ e Y, k.BoxBorrowIteAlong (e :: Y) → e = e₀ ∧ n.BoxBorrowIteAlong Y ∧
      e₀ ≠ .deref ∧ ∀ T, PathElems.toBCI (e₀ :: T) = PathElems.toBCI T)
    (hkA : ∀ T m b h τs vs ηs ζ φ, k ≠ .adt T m b h τs vs ηs ζ φ)
    (hkM : ∀ ℓ α₀ α τ_p_0 τ_p w, k ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.TrackedUncrossable D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω :=
    Call.EnvWrite.outOffset_eq hw
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  cases hr with
  | base hl' hrd =>
  rw [hl] at hl'
  cases hl'
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  have hbs : (Ω.update p out).bindings = Ω.bindings.set p (b, out) :=
    Env.bindings_update Ω p out hget
  intro d π x' root' ℓ α₀ α τ_p_0 τ_p w ho hb hrr htr hcr
  have hcur : (Env.outFrames^[d] (Ω.update p out)).curFrame.bindings.length =
      (Env.outFrames^[d] Ω).curFrame.bindings.length := by
    have h₁ := Call.Env.outOffset_succ_iterate d (Ω.update p out)
    have h₂ := Call.Env.outOffset_succ_iterate d Ω
    rw [hoff, hoff] at h₁
    omega
  have ho' : ∀ S, (Env.outFrames^[d] Ω).OutsideCurFrame ⟨π.pos, S⟩ := by
    intro S
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  rw [Call.Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  by_cases hj : π.pos + Call.Env.outOffset d Ω = p
  · rw [hj, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hb₀ : ∀ S, (Env.outFrames^[d] Ω).bindings[(⟨π.pos, S⟩ : Path).pos]? =
        some (.named x', root₀) := by
      intro S
      rw [Call.Env.iterate_outFrames_getElem?, hj]
      exact hget
    rcases Write.mutBorrow_insert_back hwr hrd hk hkM hrr with ⟨T, hS, hT⟩ | ⟨hne, w₀, hw₀⟩
    · rcases Value.WrapCrossableAt.insert_back hwr hrd hk0 hk hkS hkB hkA hcr with
        ⟨T', hS', hT'⟩ | ⟨hne', -⟩
      · rw [hS] at hS'
        have h₁ := List.append_cancel_left hS'
        simp only [List.cons.injEq, true_and] at h₁
        subst h₁
        exact hP3 d ⟨π.pos, W ++ T⟩ x' root₀ ℓ α₀ α τ_p_0 τ_p w (ho' _) (hb₀ _) hT htr hT'
      · exact absurd hS (hne' T)
    · rcases Value.WrapCrossableAt.insert_back hwr hrd hk0 hk hkS hkB hkA hcr with
        ⟨T', hS', -⟩ | ⟨-, hcr₀⟩
      · exact absurd hS' (hne T')
      · exact hP3 d ⟨π.pos, π.projs⟩ x' root₀ ℓ α₀ α τ_p_0 τ_p w₀ (ho' _) (hb₀ _) hw₀ htr hcr₀
  · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
    refine hP3 d π x' root' ℓ α₀ α τ_p_0 τ_p w (ho' π.projs) ?_ hrr htr hcr
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hb

/-- **P3 across the insertion of a spine-only node that no box/borrow path passes**
    (`Env.TrackedUncrossable.envWrite_insertT` with no box/borrow step through `k`). -/
theorem Env.TrackedUncrossable.envWrite_insert {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {n k : Value} {e₀ : PathElem} (hP3 : Env.TrackedUncrossable D L Φ Ω)
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π k Ω') (hk0 : k.childAt e₀ = some n)
    (hk : ∀ e c, k.childAt e = some c → e = e₀ ∧ c = n)
    (hkS : ∀ e Y, k.FoldedSpineAlong (e :: Y) → e = e₀ ∧ n.FoldedSpineAlong Y)
    (hkB : ∀ e Y, ¬ k.BoxBorrowIteAlong (e :: Y))
    (hkA : ∀ T m b h τs vs ηs ζ φ, k ≠ .adt T m b h τs vs ηs ζ φ)
    (hkM : ∀ ℓ α₀ α τ_p_0 τ_p w, k ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.TrackedUncrossable D L Φ Ω' :=
  hP3.envWrite_insertT hr hw hk0 hk hkS (fun e Y h => absurd h (hkB e Y)) hkA hkM

/-- **P3 across the hidden wrap of a shared reborrow** (`EvalRv` borrow/loan cases,
    `Env.KillCarry.hiddenWrap`): the inserted `SL(false, ℓ, β, v_a)` is passed by folded spines
    and (round 26, M3a) by box/borrow paths through `.loan` only, which BC paths skip.
    Prepared, unused (round 23): to be wired by the P3 threading. -/
theorem Env.TrackedUncrossable.hiddenWrap {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {v_a : Value} {ℓ : LoanId} {β : Option Lifetime} (hP3 : Env.TrackedUncrossable D L Φ Ω)
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π (.shrLoan false ℓ β v_a) Ω') :
    Env.TrackedUncrossable D L Φ Ω' := by
  refine hP3.envWrite_insertT (e₀ := .loan) hr hw rfl ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
  · intro e c hc
    cases e with
    | loan =>
        simp only [Value.childAt, Option.some.injEq] at hc
        exact ⟨rfl, hc.symm⟩
    | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  · intro e Y hY
    cases e with
    | loan => exact ⟨rfl, by simpa [Value.FoldedSpineAlong] using hY⟩
    | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at hY
  · intro e Y hY
    cases e with
    | loan =>
        exact ⟨rfl, by simpa [Value.BoxBorrowIteAlong] using hY, by decide, fun _ => rfl⟩
    | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowIteAlong] at hY

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEval
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PathElemCases
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews

@[expose] public section

/-! # P3 across the preparations (proof layer)

Round 20, `reports/bc3-w1-r20.md` item 2. P3 (`Env.TrackedUncrossable`) across a checked
environment refinement (`Refine`, the `refinement` field of `InitialPreparation` and
`CyclicPreparation`), one case per `DirectRefine` rule:
* `physical`: a binding of the current frame (`Env.TrackedUncrossable.of_outFrames_eq`);
* `initial`, `current`: the type annotations of one shared borrow
  (`Env.TrackedUncrossable.envWrite_same`);
* `cyclic`: a cyclic representation `CyclicRepr v v'` of a whole binding. It is shape-preserving:
  mutable borrows keep their fields, folded spines and box/borrow paths are kept, and a folded
  value of the target is a folded value of the source with the same header
  (`Value.WrapCrossableAt.of_cyclicRepr`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-! ### Single steps -/

theorem Value.foldedSpineAlong_resLoan_single {res : Bool} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Ty} {v_c : Value} {vis : Bool} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {e : PathElem} :
    (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).FoldedSpineAlong [e] ↔
      res = true ∧ e = .loan := by
  cases res with
  | false | true => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong]

/-- A box/borrow path through `e` is a single box/borrow step at `e` followed by a box/borrow
    path of the child. -/
theorem Value.boxBorrowAlong_cons_iff {v : Value} {e : PathElem} {Y : PathElems} :
    v.BoxBorrowAlong (e :: Y) ↔
      v.BoxBorrowAlong [e] ∧ ∃ c, v.childAt e = some c ∧ c.BoxBorrowAlong Y := by
  cases v with
  | bot o τ => cases o with | none | some _ => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong, Value.childAt]
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.BoxBorrowAlong, Value.childAt]
          exact ⟨fun ⟨c, hc, hY⟩ => ⟨⟨c, hc, trivial⟩, c, hc, hY⟩, fun ⟨_, c, hc, hY⟩ => ⟨c, hc, hY⟩⟩
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.BoxBorrowAlong, Value.childAt]
  | resLoan res => cases res with | false | true => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong, Value.childAt]
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong, Value.childAt]

/-- A cyclic representation keeps the single folded-spine and box/borrow steps (it keeps the
    head of every node, a reserved loan's flag, and the existence of each child). -/
theorem CyclicRepr.single_back {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : CyclicRepr D Δ Γ v w) (e : PathElem) :
    (w.FoldedSpineAlong [e] → v.FoldedSpineAlong [e]) ∧
      (w.BoxBorrowAlong [e] → v.BoxBorrowAlong [e]) := by
  have hc := h.childAt e
  unfold CyclicRepr at h
  split at h
  case h_3 =>
    cases e with
    | field i =>
        simp only [Value.childAt] at hc
        simp only [Value.FoldedSpineAlong, Value.BoxBorrowAlong, and_true]
        refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ => ?_⟩
        · rw [hx] at hc
          obtain ⟨y, hy, -⟩ := Option.Rel.some_right_tu hc
          exact ⟨y, hy⟩
        · rw [hx] at hc
          obtain ⟨y, hy, -⟩ := Option.Rel.some_right_tu hc
          exact ⟨y, hy⟩
    | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowAlong]
  case h_15 | h_26 | h_27 =>
    cases e with
    | field i =>
        simp only [Value.childAt] at hc
        simp only [Value.FoldedSpineAlong, Value.BoxBorrowAlong, and_true]
        refine ⟨fun ⟨x, hx⟩ => ?_, fun h => h.elim⟩
        rw [hx] at hc
        obtain ⟨y, hy, -⟩ := Option.Rel.some_right_tu hc
        exact ⟨y, hy⟩
    | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowAlong]
  case h_17 =>
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, -⟩, -⟩ := h
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · exact Value.foldedSpineAlong_resLoan_single.mpr (Value.foldedSpineAlong_resLoan_single.mp hw)
    · cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.BoxBorrowAlong] at hw
  case h_14 =>
    rename_i o _ o' _
    cases o with
    | none =>
        cases o' with
        | none | some _ => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowAlong]
    | some _ =>
        cases o' with
        | none | some _ => cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowAlong]
  case h_28 => exact h.elim
  case h_1 | h_2 | h_4 | h_5 | h_6 | h_7 | h_8 | h_9 | h_10 | h_11 | h_12 | h_13 | h_16 | h_18
    | h_19 | h_20 | h_21 | h_22 | h_23 | h_24 | h_25 =>
    cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong, Value.BoxBorrowAlong]

/-- Folded spines pull back across a cyclic representation. -/
theorem CyclicRepr.foldedSpineAlong_back {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (Y : PathElems) {v w : Value}, CyclicRepr D Δ Γ v w → w.FoldedSpineAlong Y →
      v.FoldedSpineAlong Y
  | [], _, _, _, _ => trivial
  | e :: Y, v, w, h, hw => by
      obtain ⟨hs, d, hd, hY⟩ := Value.foldedSpineAlong_cons_iff.mp hw
      have hc := h.childAt e
      rw [hd] at hc
      cases hcv : v.childAt e with
      | none =>
          rw [hcv] at hc
          cases hc
      | some c =>
          rw [hcv] at hc
          cases hc with
          | some hcd =>
              exact Value.foldedSpineAlong_cons_iff.mpr ⟨(h.single_back e).1 hs, c, hcv,
                CyclicRepr.foldedSpineAlong_back Y hcd hY⟩

/-- Box/borrow paths pull back across a cyclic representation. -/
theorem CyclicRepr.boxBorrowAlong_back {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (Y : PathElems) {v w : Value}, CyclicRepr D Δ Γ v w → w.BoxBorrowAlong Y →
      v.BoxBorrowAlong Y
  | [], _, _, _, _ => trivial
  | e :: Y, v, w, h, hw => by
      obtain ⟨hs, d, hd, hY⟩ := Value.boxBorrowAlong_cons_iff.mp hw
      have hc := h.childAt e
      rw [hd] at hc
      cases hcv : v.childAt e with
      | none =>
          rw [hcv] at hc
          cases hc
      | some c =>
          rw [hcv] at hc
          cases hc with
          | some hcd =>
              exact Value.boxBorrowAlong_cons_iff.mpr ⟨(h.single_back e).2 hs, c, hcv,
                CyclicRepr.boxBorrowAlong_back Y hcd hY⟩

/-- Box/borrow/conditional paths (F2) pull back across a cyclic representation. -/
theorem CyclicRepr.boxBorrowIteAlong_back {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (Y : PathElems) {v w : Value}, CyclicRepr D Δ Γ v w → w.BoxBorrowIteAlong Y →
      v.BoxBorrowIteAlong Y
  | [], _, _, _, _ => trivial
  | e :: Y, v, w, h, hw => by
      obtain ⟨hs, d, hd, hY⟩ := Value.boxBorrowIteAlong_cons_iff.mp hw
      have hc := h.childAt e
      rw [hd] at hc
      obtain ⟨c, hcv, hcd⟩ := Option.Rel.some_right_tu hc
      have hs' : v.BoxBorrowIteAlong [e] := by
        rcases Value.boxBorrowIteAlong_single.mp hs with hb | ⟨rfl, -⟩ | ⟨rfl, hl⟩
        · exact Value.boxBorrowIteAlong_single.mpr (.inl ((h.single_back _).2 hb))
        · exact Value.boxBorrowIteAlong_single.mpr (.inr (.inl ⟨rfl, c, hcv⟩))
        · exact Value.boxBorrowIteAlong_single.mpr (.inr (.inr ⟨rfl, (h.single_back _).1 hl⟩))
      exact Value.boxBorrowIteAlong_cons_iff.mpr ⟨hs', c, hcv,
        CyclicRepr.boxBorrowIteAlong_back Y hcd hY⟩

/-- **Wrap-crossability pulls back across a cyclic representation**: the folded value of the
    target is a folded value of the source with the same header (a cyclic representation only
    unfolds, `q = false → true`). -/
theorem Value.WrapCrossableAt.of_cyclicRepr {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    {S : PathElems} (h : CyclicRepr D Δ Γ v w) (hcr : w.WrapCrossableAt D S) :
    v.WrapCrossableAt D S := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vs', ηs, ζ, φ, k, hk, R, P₂, rfl, hQ, hrK, hB, hT⟩ := hcr
  obtain ⟨r, hr, hrel⟩ := h.read_back hrK
  have hc := hrel.childAt (.field k)
  cases r with
  | adt T₀ n₀ q αs₀ τs₀ vs ηs₀ ζ₀ φ₀ =>
      unfold CyclicRepr at hrel
      obtain ⟨rfl, rfl, rfl, hq, -, rfl, hζφ⟩ := hrel
      obtain ⟨rfl, rfl⟩ := hζφ rfl
      rcases hq with ⟨rfl, rfl⟩ | ⟨-, h₁, -⟩
      · simp only [Value.childAt, List.getElem?_eq_getElem hk] at hc
        cases hvk : vs[k]? with
        | none =>
            rw [hvk] at hc
            cases hc
        | some u =>
            rw [hvk] at hc
            cases hc with
            | some hu =>
                obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hvk
                exact ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk₀, R, P₂, rfl,
                  h.foldedSpineAlong_back Q hQ, hr, hu.boxBorrowIteAlong_back _ hB, hT⟩
      · cases h₁
  | bot o τ => cases o with | none | some _ => simp [CyclicRepr] at hrel
  | _ => simp [CyclicRepr] at hrel

/-- A mutable borrow of the target of a cyclic representation is one of the source, with the
    same fields. -/
theorem CyclicRepr.mutBorrow_back_tu {Δ : TyVarCtx} {Γ : LftCtx} {r : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : CyclicRepr D Δ Γ r (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ w₀, r = .mutBorrow ℓ α₀ α τ_p_0 τ_p w₀ := by
  cases r with
  | mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀ =>
      unfold CyclicRepr at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h
      exact ⟨w₀, rfl⟩
  | bot o τ => cases o with | none | some _ => simp [CyclicRepr] at h
  | _ => simp [CyclicRepr] at h

/-! ### Environment level -/

/-- **P3 across the replacement of a whole binding by a cyclic representation of it.** -/
theorem Env.TrackedUncrossable.envWrite_cyclicRepr {Δ : TyVarCtx} {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {i : Nat} {v v' : Value}
    (hP3 : Env.TrackedUncrossable D L Φ Ω) (hl : Ω.lookup i = some v)
    (hrel : _root_.BorrowCheck.LLBCA.CyclicRepr D Δ Γ v v') (hw : EnvWrite Ω ⟨i, []⟩ v' Ω') :
    Env.TrackedUncrossable D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω :=
    Call.EnvWrite.outOffset_eq hw
  cases hw with
  | @base root out hl' hwr hΩ =>
  rw [hl] at hl'
  cases hl'
  have hout : out = v' := by
    cases hwr with
    | base _ ho => exact ho
    | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse => simp_all
  subst hout
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = v at hroot
  subst hroot hΩ
  have hbs : (Ω.update i out).bindings = Ω.bindings.set i (b, out) :=
    Env.bindings_update Ω i out hget
  intro d π x' root' ℓ α₀ α τ_p_0 τ_p w ho hb hrr htr hcr
  have hcur : (Env.outFrames^[d] (Ω.update i out)).curFrame.bindings.length =
      (Env.outFrames^[d] Ω).curFrame.bindings.length := by
    have h₁ := Call.Env.outOffset_succ_iterate d (Ω.update i out)
    have h₂ := Call.Env.outOffset_succ_iterate d Ω
    rw [hoff, hoff] at h₁
    omega
  have ho' : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  rw [Call.Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  by_cases hj : π.pos + Call.Env.outOffset d Ω = i
  · rw [hj, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨r, hr₀, hrr₀⟩ := hrel.read_back hrr
    obtain ⟨w₀, rfl⟩ := CyclicRepr.mutBorrow_back_tu hrr₀
    refine hP3 d π x' root₀ ℓ α₀ α τ_p_0 τ_p w₀ ho' ?_ hr₀ htr
      (Value.WrapCrossableAt.of_cyclicRepr hrel hcr)
    rw [Call.Env.iterate_outFrames_getElem?, hj]
    exact hget
  · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
    refine hP3 d π x' root' ℓ α₀ α τ_p_0 τ_p w ho' ?_ hrr htr hcr
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hb

/-- P3 across the rewrite of one shared borrow's type annotations (`DirectRefine.initial`,
    `.current`): the node has no child and is no spine, box/borrow, ADT or mutable-borrow node. -/
theorem Env.TrackedUncrossable.shrBorrow_retype {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {i : Nat} {v v' : Value} {Pi : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ τ' : BC.Ty}
    {α : Option Lifetime} (hP3 : Env.TrackedUncrossable D L Φ Ω) (hl : Ω.lookup i = some v)
    (hr : Read v Pi (.shrBorrow ℓ α₀ τ₀ α τ)) (hwv : Write v Pi (.shrBorrow ℓ α₀ τ'₀ α τ') v')
    (hw : EnvWrite Ω ⟨i, []⟩ v' Ω') : Env.TrackedUncrossable D L Φ Ω' := by
  have hΩ' : Ω' = Ω.update i v' := by
    cases hw with
    | @base root out hl' hwr hΩ =>
        rw [hl] at hl'
        cases hl'
        have hout : out = v' := by
          cases hwr with
          | base _ ho => exact ho
          | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow
          | virtualMutLoan | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan
          | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse => simp_all
        rw [hΩ, hout]
  subst hΩ'
  refine hP3.envWrite_same (π := ⟨i, Pi⟩) (.base hl hr) (.base hl hwv rfl) ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ h => by cases h)
  · intro e
    cases e with | deref | loan | bot | var | cycle | field _ | ifThenElse => rfl
  · intro Y hY
    cases Y with
    | nil => trivial
    | cons e Y => simp [Value.BoxBorrowAlong] at hY
  · intro Y hY
    cases Y with
    | nil => trivial
    | cons e Y => simp [Value.FoldedSpineAlong] at hY

/-- **P3 across one checked refinement step** (`DirectRefine`).
    Prepared, unused (round 23): to be wired by the P3 threading. -/
theorem Env.TrackedUncrossable.directRefine {Δ : TyVarCtx} {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (hP3 : Env.TrackedUncrossable D L Φ Ω)
    (h : DirectRefine D Δ Γ Ω Ω') : Env.TrackedUncrossable D L Φ Ω' := by
  cases h with
  | physical hl _ _ _ _ hw hi _ =>
      cases hw with
      | base _ _ hΩ =>
          subst hΩ
          exact hP3.of_outFrames_eq (Env.outFrames_update_of_lt Ω _ _ hi)
  | initial hl hr _ _ hwv _ hw => exact hP3.shrBorrow_retype hl hr hwv hw
  | current hl hsp _ _ _ hwv _ hw => exact hP3.shrBorrow_retype hl hsp.read hwv hw
  | cyclic hl hrel _ _ _ _ hw => exact hP3.envWrite_cyclicRepr hl hrel hw

/-- **P3 across a checked refinement** (`Refine`).
    Prepared, unused (round 23): to be wired by the P3 threading. -/
theorem Env.TrackedUncrossable.refine {Δ : TyVarCtx} {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω')
    (hP3 : Env.TrackedUncrossable D L Φ Ω) : Env.TrackedUncrossable D L Φ Ω' := by
  induction h with
  | refl h => exact h ▸ hP3
  | step h₁ _ ih => exact ih (hP3.directRefine h₁)

/-- **P3 across the initial preparation** (the twin of `Env.KillCarry.initialPreparation`).
    Prepared, unused (round 23): to be wired by the P3 threading. -/
theorem Env.TrackedUncrossable.initialPreparation {Δ : TyVarCtx} {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : InitialPreparation D Δ Γ Ω Ω')
    (hP3 : Env.TrackedUncrossable D L Φ Ω) : Env.TrackedUncrossable D L Φ Ω' :=
  hP3.refine h.refinement

/-- **P3 across the cyclic preparation** (the twin of `Env.KillCarry.cyclicPreparation`).
    Prepared, unused (round 23): to be wired by the P3 threading. -/
theorem Env.TrackedUncrossable.cyclicPreparation {Δ : TyVarCtx} {Γ : LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} (h : CyclicPreparation D Δ Γ Ω Ω')
    (hP3 : Env.TrackedUncrossable D L Φ Ω) : Env.TrackedUncrossable D L Φ Ω' :=
  hP3.refine h.refinement

end BorrowCheck.LLBCA

end

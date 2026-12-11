module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden

@[expose] public section

/-! # P3 across the dead-hidden cleanup (proof layer, round 26, M3a)

`reports/bc3-invest-history.md` M3a, `reports/bc3-w1-r26.md`. Box/borrow paths pass the loan
nodes folded spines pass (`Value.BoxBorrowIteAlong`, round 26), and BC paths skip their `.loan`
step (`PathElems.toBCI`). `Env.dropDeadHidden` only removes such nodes (a hidden shared loan
whose lifetime is `∅`), so a wrap-crossable borrow of the cleaned state is one of the state
before, at the path with the removed `.loan` steps put back:
`Env.TrackedUncrossable.dropDeadHidden`. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- A node the dead-hidden cleanup keeps (not a hidden shared loan with lifetime `∅`). -/
def Value.DdhKept (σ : Value) : Prop := ∀ ℓ c, σ ≠ .shrLoan false ℓ none c

/-- **A spine or box/borrow step of a kept node's cleanup** is one of the node, into the cleanup
    of its child. -/
theorem Value.dropDeadHidden_step_tu {σ : Value} (hnd : σ.DdhKept) {e : PathElem} {d' : Value}
    (hs : σ.dropDeadHidden.FoldedSpineAlong [e] ∨ σ.dropDeadHidden.BoxBorrowIteAlong [e])
    (hc : σ.dropDeadHidden.childAt e = some d') :
    ∃ d, σ.childAt e = some d ∧ d' = d.dropDeadHidden ∧
      (σ.dropDeadHidden.FoldedSpineAlong [e] → σ.FoldedSpineAlong [e]) ∧
      (σ.dropDeadHidden.BoxBorrowIteAlong [e] → σ.BoxBorrowIteAlong [e]) := by
  cases σ with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.dropDeadHidden, Value.childAt, Values.dropDeadHidden_eq_map,
            List.getElem?_map, Option.map_eq_some_iff] at hc
          obtain ⟨d, hd, rfl⟩ := hc
          refine ⟨d, by simp [Value.childAt, hd], rfl, fun _ => ?_, fun _ => ?_⟩
          · exact ⟨d, hd, trivial⟩
          · exact ⟨d, hd, trivial⟩
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.dropDeadHidden, Value.childAt] at hc
  | adt T n cons h τs vs ηs ζ φ =>
      cases e with
      | field i =>
          simp only [Value.dropDeadHidden, Value.childAt, Values.dropDeadHidden_eq_map,
            List.getElem?_map, Option.map_eq_some_iff] at hc
          obtain ⟨d, hd, rfl⟩ := hc
          refine ⟨d, by simp [Value.childAt, hd], rfl, fun _ => ⟨d, hd, trivial⟩, fun h => ?_⟩
          simp [Value.dropDeadHidden, Value.BoxBorrowIteAlong] at h
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.dropDeadHidden, Value.childAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.dropDeadHidden, Value.childAt, Values.dropDeadHidden_eq_map,
            List.getElem?_map, Option.map_eq_some_iff] at hc
          obtain ⟨d, hd, rfl⟩ := hc
          refine ⟨d, by simp [Value.childAt, hd], rfl, fun _ => ⟨d, hd, trivial⟩, fun h => ?_⟩
          simp [Value.dropDeadHidden, Value.BoxBorrowIteAlong] at h
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.dropDeadHidden, Value.childAt] at hc
  | shrLoan vis ℓ α c =>
      cases vis with
      | true =>
          cases e with
          | loan =>
              simp only [Value.dropDeadHidden, Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ⟨c, rfl, rfl, fun _ => trivial, fun _ => trivial⟩
          | deref | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.dropDeadHidden, Value.childAt] at hc
      | false =>
          cases α with
          | none => exact absurd rfl (hnd ℓ c)
          | some a =>
              cases e with
              | loan =>
                  simp only [Value.dropDeadHidden, Value.childAt, Option.some.injEq] at hc
                  subst hc
                  exact ⟨c, rfl, rfl, fun _ => trivial, fun _ => trivial⟩
              | deref | bot | var | cycle | field _ | ifThenElse =>
                  simp [Value.dropDeadHidden, Value.childAt] at hc
  | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
      cases e with
      | loan =>
          simp only [Value.dropDeadHidden, Value.childAt, Option.some.injEq] at hc
          subst hc
          refine ⟨c, rfl, rfl, fun h => ?_, fun h => ?_⟩
          · cases res with
            | true => trivial
            | false => simp [Value.dropDeadHidden, Value.FoldedSpineAlong] at h
          · cases res with
            | true => trivial
            | false => simp [Value.dropDeadHidden, Value.BoxBorrowIteAlong] at h
      | deref | bot | var | cycle | field _ | ifThenElse =>
          simp [Value.dropDeadHidden, Value.childAt] at hc
  | box c | mutBorrow _ _ _ _ _ c =>
      cases e with
      | deref =>
          simp only [Value.dropDeadHidden, Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨c, rfl, rfl, fun _ => trivial, fun _ => trivial⟩
      | loan | bot | var | cycle | field _ | ifThenElse =>
          simp [Value.dropDeadHidden, Value.childAt] at hc
  | fakeMutLoan _ c | activatedResLoan _ _ _ _ _ c | activatedResBorrow _ _ _ _ c =>
      cases e with
      | loan =>
          simp only [Value.dropDeadHidden, Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨c, rfl, rfl, fun _ => trivial, fun _ => trivial⟩
      | deref | bot | var | cycle | field _ | ifThenElse =>
          simp [Value.dropDeadHidden, Value.childAt] at hc
  | ifThenElse _ _ c _ _ =>
      cases e with
      | ifThenElse =>
          simp only [Value.dropDeadHidden, Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨c, rfl, rfl, fun _ => trivial, fun _ => trivial⟩
      | deref | loan | bot | var | cycle | field _ =>
          simp [Value.dropDeadHidden, Value.childAt] at hc
  | virtualMutLoan _ _ c _ _ =>
      cases e with
      | loan =>
          simp only [Value.dropDeadHidden, Value.childAt, Option.some.injEq] at hc
          subst hc
          refine ⟨c, rfl, rfl, fun h => ?_, fun h => ?_⟩
          · simp [Value.dropDeadHidden, Value.FoldedSpineAlong] at h
          · simp [Value.dropDeadHidden, Value.BoxBorrowIteAlong] at h
      | deref | bot | var | cycle | field _ | ifThenElse =>
          simp [Value.dropDeadHidden, Value.childAt] at hc
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => simp [Value.dropDeadHidden, Value.childAt] at hc
      | some c =>
          cases e with
          | bot =>
              simp only [Value.dropDeadHidden, Value.childAt, Option.some.injEq] at hc
              subst hc
              refine ⟨c, rfl, rfl, fun h => ?_, fun h => ?_⟩
              · simp [Value.FoldedSpineAlong] at h
              · simp [Value.BoxBorrowIteAlong] at h
          | deref | loan | var | cycle | field _ | ifThenElse =>
              simp [Value.dropDeadHidden, Value.childAt] at hc
  | var _ c | pinnedMutBorrow _ _ _ _ _ _ c | cyclicMutBorrow _ _ _ _ _ _ _ c
  | cyclicResLoan _ _ _ _ _ _ _ c =>
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse =>
          simp [Value.dropDeadHidden, Value.FoldedSpineAlong, Value.BoxBorrowIteAlong] at hs
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow
  | cyclicResBorrow | fnPtr =>
      cases e with
      | deref | loan | bot | var | cycle | field _ | ifThenElse =>
          simp [Value.dropDeadHidden, Value.childAt] at hc

/-- A node the cleanup does not keep is a dead hidden shared loan. -/
theorem Value.DdhKept.not_elim {σ : Value} (h : ¬ σ.DdhKept) :
    ∃ ℓ c, σ = .shrLoan false ℓ none c := by
  unfold Value.DdhKept at h
  push Not at h
  exact h

theorem PathElems.toBCI_cons_congr {P Q : PathElems} (e : PathElem)
    (h : PathElems.toBCI P = PathElems.toBCI Q) :
    PathElems.toBCI (e :: P) = PathElems.toBCI (e :: Q) := by
  cases e with
  | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [PathElems.toBCI, h]

/-- The cleanup of a kept node is a mutable borrow only if the node is one with the same fields. -/
theorem Value.dropDeadHidden_eq_mutBorrow_tu {σ : Value} (hnd : σ.DdhKept) {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (h : σ.dropDeadHidden = .mutBorrow ℓ α₀ α τ_p_0 τ_p w') :
    ∃ w, σ = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ w' = w.dropDeadHidden := by
  cases σ with
  | mutBorrow ℓ' a₀ a p₀ p w =>
      simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨w, rfl, rfl⟩
  | shrLoan vis ℓ' a c =>
      cases vis with
      | true => simp [Value.dropDeadHidden] at h
      | false =>
          cases a with
          | none => exact absurd rfl (hnd ℓ' c)
          | some a => simp [Value.dropDeadHidden] at h
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => simp [Value.dropDeadHidden] at h
      | some c => simp [Value.dropDeadHidden] at h
  | lit | var | tuple | mutLoan | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
  | variants | fnPtr | ifThenElse => simp [Value.dropDeadHidden] at h

/-- The cleanup of a kept node is a folded value only if the node is one with the same header,
    whose fields it cleans. -/
theorem Value.dropDeadHidden_eq_adt_tu {σ : Value} (hnd : σ.DdhKept) {T : String} {n : Nat}
    {cons : Bool} {h : Option AdtHeader} {τs : List BC.Ty} {vs' : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (he : σ.dropDeadHidden = .adt T n cons h τs vs' ηs ζ φ) :
    ∃ vs, σ = .adt T n cons h τs vs ηs ζ φ ∧ vs' = vs.map Value.dropDeadHidden := by
  cases σ with
  | adt T' n' c' h' τs' vs ηs' ζ' φ' =>
      simp only [Value.dropDeadHidden, Value.adt.injEq, Values.dropDeadHidden_eq_map] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      exact ⟨vs, rfl, rfl⟩
  | shrLoan vis ℓ' a c =>
      cases vis with
      | true => simp [Value.dropDeadHidden] at he
      | false =>
          cases a with
          | none => exact absurd rfl (hnd ℓ' c)
          | some a => simp [Value.dropDeadHidden] at he
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none => simp [Value.dropDeadHidden] at he
      | some c => simp [Value.dropDeadHidden] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | variants | fnPtr | ifThenElse => simp [Value.dropDeadHidden] at he

/-- **Box/borrow/conditional paths of the cleanup lift** to the value, with the same BC path. -/
theorem Value.boxBorrowIteAlong_of_dropDeadHidden :
    ∀ (w : Value) (P' : PathElems), w.dropDeadHidden.BoxBorrowIteAlong P' →
      ∃ P, w.BoxBorrowIteAlong P ∧ PathElems.toBCI P = PathElems.toBCI P'
  | w, P', h => by
    by_cases hnd : w.DdhKept
    · cases P' with
      | nil => exact ⟨[], trivial, rfl⟩
      | cons e P'' =>
          obtain ⟨hs, d', hd', hY⟩ := Value.boxBorrowIteAlong_cons_iff.mp h
          obtain ⟨d, hd, rfl, -, hsB⟩ := Value.dropDeadHidden_step_tu hnd (.inr hs) hd'
          have hlt := Value.sizeOf_childAt hd
          obtain ⟨P₀, hP₀, hbc⟩ := Value.boxBorrowIteAlong_of_dropDeadHidden d P'' hY
          exact ⟨e :: P₀, Value.boxBorrowIteAlong_cons_iff.mpr ⟨hsB hs, d, hd, hP₀⟩,
            PathElems.toBCI_cons_congr e hbc⟩
    · obtain ⟨ℓ, c, rfl⟩ := Value.DdhKept.not_elim hnd
      have hlt : sizeOf c < sizeOf (Value.shrLoan false ℓ none c) := by simp
      obtain ⟨P, hP, hbc⟩ := Value.boxBorrowIteAlong_of_dropDeadHidden c P'
        (by simpa [Value.dropDeadHidden] using h)
      exact ⟨.loan :: P, hP, by simpa [PathElems.toBCI] using hbc⟩
termination_by w => sizeOf w

/-- **A borrow on a box/borrow path of the cleanup lifts** to the value, with the same fields
    and the same BC path. -/
theorem Value.boxBorrowRead_of_dropDeadHidden {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} :
    ∀ (σ : Value) (R' P₂' : PathElems) (w' : Value),
      Read σ.dropDeadHidden R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
      σ.dropDeadHidden.BoxBorrowIteAlong (R' ++ .deref :: P₂') →
      ∃ R P₂ w, Read σ R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        σ.BoxBorrowIteAlong (R ++ .deref :: P₂) ∧
        PathElems.toBCI (R ++ .deref :: P₂) = PathElems.toBCI (R' ++ .deref :: P₂')
  | σ, R', P₂', w', hr, h => by
    by_cases hnd : σ.DdhKept
    · cases R' with
      | nil =>
          have hx := Read.det hr (.base rfl rfl)
          obtain ⟨w, rfl, rfl⟩ := Value.dropDeadHidden_eq_mutBorrow_tu hnd hx.symm
          simp only [List.nil_append, Value.dropDeadHidden, Value.BoxBorrowIteAlong] at h
          obtain ⟨P₂, hP₂, hbc⟩ := Value.boxBorrowIteAlong_of_dropDeadHidden w P₂' h
          exact ⟨[], P₂, w, .base rfl rfl, hP₂, by
            simpa using PathElems.toBCI_cons_congr .deref hbc⟩
      | cons e R'' =>
          obtain ⟨d', hd', hrd⟩ := Read.cons_iff.mp hr
          obtain ⟨hs, d'', hd'', hY⟩ := Value.boxBorrowIteAlong_cons_iff.mp h
          rw [hd'] at hd''
          cases hd''
          obtain ⟨d, hd, rfl, -, hsB⟩ := Value.dropDeadHidden_step_tu hnd (.inr hs) hd'
          have hlt := Value.sizeOf_childAt hd
          obtain ⟨R, P₂, w, hR, hB, hbc⟩ :=
            Value.boxBorrowRead_of_dropDeadHidden d R'' P₂' w' hrd hY
          exact ⟨e :: R, P₂, w, Read.cons_iff.mpr ⟨d, hd, hR⟩,
            Value.boxBorrowIteAlong_cons_iff.mpr ⟨hsB hs, d, hd, hB⟩,
            by simpa using PathElems.toBCI_cons_congr e hbc⟩
    · obtain ⟨ℓ', c, rfl⟩ := Value.DdhKept.not_elim hnd
      have hlt : sizeOf c < sizeOf (Value.shrLoan false ℓ' none c) := by simp
      obtain ⟨R, P₂, w, hR, hB, hbc⟩ := Value.boxBorrowRead_of_dropDeadHidden c R' P₂' w'
        (by simpa [Value.dropDeadHidden] using hr) (by simpa [Value.dropDeadHidden] using h)
      exact ⟨.loan :: R, P₂, w, Read.cons_iff.mpr ⟨c, rfl, hR⟩, hB,
        by simpa [PathElems.toBCI] using hbc⟩
termination_by σ => sizeOf σ

/-- **A folded spine of the cleanup reaching a folded value lifts** to the value: a folded spine
    reaching the folded value whose fields the cleanup cleans. -/
theorem Value.foldedSpineRead_of_dropDeadHidden {T : String} {n : Nat} {cons : Bool}
    {h : Option AdtHeader} {τs : List BC.Ty} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} :
    ∀ (σ : Value) (Q' : PathElems) (vs' : List Value), σ.dropDeadHidden.FoldedSpineAlong Q' →
      Read σ.dropDeadHidden Q' (.adt T n cons h τs vs' ηs ζ φ) →
      ∃ Q vs, σ.FoldedSpineAlong Q ∧ Read σ Q (.adt T n cons h τs vs ηs ζ φ) ∧
        vs' = vs.map Value.dropDeadHidden
  | σ, Q', vs', hs, hr => by
    by_cases hnd : σ.DdhKept
    · cases Q' with
      | nil =>
          have hx := Read.det hr (.base rfl rfl)
          obtain ⟨vs, rfl, rfl⟩ := Value.dropDeadHidden_eq_adt_tu hnd hx.symm
          exact ⟨[], vs, trivial, .base rfl rfl, rfl⟩
      | cons e Q'' =>
          obtain ⟨d', hd', hrd⟩ := Read.cons_iff.mp hr
          obtain ⟨hs₁, d'', hd'', hY⟩ := Value.foldedSpineAlong_cons_iff.mp hs
          rw [hd'] at hd''
          cases hd''
          obtain ⟨d, hd, rfl, hsS, -⟩ := Value.dropDeadHidden_step_tu hnd (.inl hs₁) hd'
          have hlt := Value.sizeOf_childAt hd
          obtain ⟨Q, vs, hQ, hrQ, hvs⟩ := Value.foldedSpineRead_of_dropDeadHidden d Q'' vs' hY hrd
          exact ⟨e :: Q, vs, Value.foldedSpineAlong_cons_iff.mpr ⟨hsS hs₁, d, hd, hQ⟩,
            Read.cons_iff.mpr ⟨d, hd, hrQ⟩, hvs⟩
    · obtain ⟨ℓ', c, rfl⟩ := Value.DdhKept.not_elim hnd
      have hlt : sizeOf c < sizeOf (Value.shrLoan false ℓ' none c) := by simp
      obtain ⟨Q, vs, hQ, hrQ, hvs⟩ := Value.foldedSpineRead_of_dropDeadHidden c Q' vs'
        (by simpa [Value.dropDeadHidden] using hs) (by simpa [Value.dropDeadHidden] using hr)
      exact ⟨.loan :: Q, vs, hQ, Read.cons_iff.mpr ⟨c, rfl, hrQ⟩, hvs⟩
termination_by σ => sizeOf σ

/-- **A wrap-crossable borrow of the cleanup is one of the value** (round 26, M3a), at the path
    with the removed `.loan` steps put back, with the same fields. -/
theorem Value.WrapCrossableAt.of_dropDeadHidden {root : Value} {S' : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (hr : Read root.dropDeadHidden S' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hcr : root.dropDeadHidden.WrapCrossableAt D S') :
    ∃ S w, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root.WrapCrossableAt D S := by
  obtain ⟨Q', T, n, αs, θ₀, τs, vs', ηs, ζ, φ, k, hk, R', P₂', rfl, hQ, hrK, hB, hT⟩ := hcr
  obtain ⟨Q, vs, hQ₀, hrQ, rfl⟩ := Value.foldedSpineRead_of_dropDeadHidden root Q' vs' hQ hrK
  have hk₀ : k < vs.length := by simpa using hk
  obtain ⟨K, hK, hKr⟩ := Read.split hr
  obtain rfl := Read.det hK hrK
  obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hKr
  simp only [Value.childAt, List.getElem?_map, List.getElem?_eq_getElem hk₀,
    Option.map_some, Option.some.injEq] at hc
  subst hc
  simp only [List.getElem_map] at hB
  obtain ⟨R, P₂, w, hR, hB₀, hbc⟩ := Value.boxBorrowRead_of_dropDeadHidden vs[k] R' P₂' w' hcr hB
  refine ⟨Q ++ .field k :: R, w, hrQ.append (Read.cons_iff.mpr ⟨vs[k], ?_, hR⟩),
    ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk₀, R, P₂, rfl, hQ₀, hrQ, hB₀,
      fun T_d hT' hk' => hbc ▸ hT T_d hT' hk'⟩⟩
  simp [Value.childAt, List.getElem?_eq_getElem hk₀]

/-- **P3 across the dead-hidden cleanup** (round 26, M3a; `endPhase_TODO` (iii)). -/
theorem Env.TrackedUncrossable.dropDeadHidden {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (hP3 : Env.TrackedUncrossable D L Φ Ω) : Env.TrackedUncrossable D L Φ Ω.dropDeadHidden := by
  have hoff : ∀ d, Call.Env.outOffset d Ω.dropDeadHidden = Call.Env.outOffset d Ω := fun d =>
    Call.Env.outOffset_of_frames d (Env.frames_dropDeadHidden Ω).symm
  intro d π x' root' ℓ α₀ α τ_p_0 τ_p w ho hb hrr htr hcr
  have hcur : (Env.outFrames^[d] Ω.dropDeadHidden).curFrame.bindings.length =
      (Env.outFrames^[d] Ω).curFrame.bindings.length := by
    have h₁ := Call.Env.outOffset_succ_iterate d Ω.dropDeadHidden
    have h₂ := Call.Env.outOffset_succ_iterate d Ω
    rw [hoff, hoff] at h₁
    omega
  have ho' : ∀ S, (Env.outFrames^[d] Ω).OutsideCurFrame ⟨π.pos, S⟩ := by
    intro S
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  rw [Call.Env.iterate_outFrames_getElem?, hoff, Env.bindings_dropDeadHidden,
    List.getElem?_map] at hb
  obtain ⟨⟨b, v⟩, hsrc, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨S, w₀, hr₀, hcr₀⟩ := Value.WrapCrossableAt.of_dropDeadHidden hrr hcr
  refine hP3 d ⟨π.pos, S⟩ x' v ℓ α₀ α τ_p_0 τ_p w₀ (ho' S) ?_ hr₀ htr hcr₀
  rw [Call.Env.iterate_outFrames_getElem?]
  exact hsrc

end BorrowCheck.LLBCA

end

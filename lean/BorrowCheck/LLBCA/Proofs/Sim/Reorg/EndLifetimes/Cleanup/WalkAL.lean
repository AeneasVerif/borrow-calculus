module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXEval
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterRevealedSteps

/-!
# The ARL-LIFT step of the post-phase walk: the step-quantified carries (round m163B)

The ARL-LIFT step (`Env.PostWalkStepAL_m140D`) inserts the compound node
`nd = SL(ℓ₁, γ₁){… SL(ℓ_m, γ_m){ARL(α', τ_p', τ_c', β', X, N)}}` over the node `N` at the
loan-spine path `P` of the field `k` of a fold anchor. Seen from the binding it is an insertion, as
the ⊥-wrap of `Env.PostWalkStepB`; below the ARL no position is exposed (`Value.InArlArbContent`)
nor visible up to folded values (`Value.VisibleAlongUpToFolded` stops at an ARL).

* `Env.PostWalkStepAL_m140D.p3X_m163B`: P3-X across the step (the AL case of the row
  `Env.WalkOpen.walkP3X_m139A`), by the insertion kit of `TrackedUncrossableXEval.lean` applied to
  the ARL and then to each shared loan.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The inserted compound node -/

/-- Proof-only (round m163B): **the path through the shared loans of `Value.shrWrap_m117C Ls`.** -/
def loansPath_m163B (Ls : List (LoanId × Option Lifetime)) : PathElems :=
  List.replicate Ls.length .loan

/-- The wrapped value is read below the shared loans. -/
theorem Value.shrWrap_read_m163B :
    ∀ (Ls : List (LoanId × Option Lifetime)) (v : Value),
      Read (Value.shrWrap_m117C Ls v) (loansPath_m163B Ls) v
  | [], _ => .base rfl rfl
  | (ℓ, γ) :: Ls, v =>
      Read.cons_iff.mpr ⟨Value.shrWrap_m117C Ls v, by simp [Value.shrWrap_m117C, Value.childAt],
        Value.shrWrap_read_m163B Ls v⟩

/-- A read in a shared-loan wrap is a shared loan of the wrap or a read below it. -/
theorem Value.shrWrap_read_cases_m163B :
    ∀ (Ls : List (LoanId × Option Lifetime)) (v : Value) (S : PathElems) (r : Value),
      Read (Value.shrWrap_m117C Ls v) S r →
      (∃ T, S = loansPath_m163B Ls ++ T ∧ Read v T r) ∨
        ∃ (vis : Bool) (ℓ : LoanId) (γ : Option Lifetime) (c : Value), r = .shrLoan vis ℓ γ c
  | [], _, S, _, h => .inl ⟨S, rfl, h⟩
  | (ℓ, γ) :: Ls, v, S, r, h => by
      cases S with
      | nil =>
          obtain rfl := Read.det h (.base rfl rfl)
          exact .inr ⟨true, ℓ, γ, _, rfl⟩
      | cons e S =>
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h
          cases e with
          | loan =>
              simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hc
              subst hc
              rcases Value.shrWrap_read_cases_m163B Ls v S r hcr with ⟨T, rfl, hT⟩ | h'
              · exact .inl ⟨T, by simp [loansPath_m163B, List.replicate_succ], hT⟩
              · exact .inr h'
          | deref | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.shrWrap_m117C, Value.childAt] at hc

/-- The visibility up to folded values through a shared-loan wrap is the wrapped value's. -/
theorem Value.shrWrap_visibleUpToFolded_m163B :
    ∀ (Ls : List (LoanId × Option Lifetime)) (v : Value) (T : PathElems),
      (Value.shrWrap_m117C Ls v).VisibleAlongUpToFolded (loansPath_m163B Ls ++ T) ↔
        v.VisibleAlongUpToFolded T
  | [], _, _ => Iff.rfl
  | (ℓ, γ) :: Ls, v, T => by
      simpa [Value.shrWrap_m117C, loansPath_m163B, List.replicate_succ,
        Value.VisibleAlongUpToFolded] using Value.shrWrap_visibleUpToFolded_m163B Ls v T

/-! ### P3-X across the step -/

/-- **P3-X across the insertion of a shared loan of any visibility** (the twin of
    `Env.TrackedUncrossableX.hiddenWrap_m23`, whose proof does not read the visibility). -/
theorem Env.TrackedUncrossableX.slWrap_m163B {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {v_a : Value} {vis : Bool} {ℓ : LoanId} {β : Option Lifetime}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π (.shrLoan vis ℓ β v_a) Ω') :
    Env.TrackedUncrossableX D L Φ Ω' := by
  refine hP3.envWrite_insertT_m23 (e₀ := .loan) hr hw rfl ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h) ?_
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
  · intro x v v' T hv hv' hx
    obtain ⟨p, W⟩ := π
    cases hw with
    | @base root out hl hwr hΩ =>
    cases hr with
    | base hl' hrd =>
    rw [hl] at hl'
    cases hl'
    subst hΩ
    have hl₀ : Ω.lookup p = some v := by simp [Env.lookup, hv]
    rw [hl] at hl₀
    cases hl₀
    obtain ⟨⟨b, r₀⟩, hget, -⟩ := Option.map_eq_some_iff.mp hl
    rw [Env.bindings_update Ω p out hget,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hv'
    simp only [Option.some.injEq, Prod.mk.injEq] at hv'
    obtain ⟨-, rfl⟩ := hv'
    exact Value.ExposedMB.slBack_m23 hrd hwr hx

/-- **P3-X across the insertion of an activated reserved loan**: below it no position is exposed
    (`Value.InArlArbContent`), so the exposure pull-back of
    `Env.TrackedUncrossableX.envWrite_insertT_m23` is vacuous. -/
theorem Env.TrackedUncrossableX.arlWrap_m163B {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {N : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω)
    (hr : EnvRead Ω π N) (hw : EnvWrite Ω π (.activatedResLoan α τ_p τ_c β τ_f N) Ω') :
    Env.TrackedUncrossableX D L Φ Ω' := by
  refine hP3.envWrite_insertT_m23 (e₀ := .loan) hr hw rfl ?_ ?_ ?_
    (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h) ?_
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
  · intro x v v' T _ hv' hx
    obtain ⟨hl, hrd⟩ := hw.read_written
    have hl' : Ω'.lookup π.pos = some v' := by simp [Env.lookup, hv']
    rw [hl] at hl'
    cases hl'
    exact (hx.2.2 ⟨π.projs, T, _, rfl, hrd, .inr ⟨α, τ_p, τ_c, β, τ_f, N, rfl⟩⟩).elim

/-- **P3-X across the shared loans of a wrap, inserted one by one** over a node `x` already
    written at `W` of the binding `i`. -/
theorem Env.TrackedUncrossableX.shrWrapAt_m163B {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {i : Nat} {root y x : Value} {W : PathElems} (hl : Ω.lookup i = some root)
    (hrW : Read root W y) :
    ∀ (Ls : List (LoanId × Option Lifetime)) {out₁ out : Value}, Write root W x out₁ →
      Env.TrackedUncrossableX D L Φ (Ω.update i out₁) →
      Write root W (Value.shrWrap_m117C Ls x) out →
      Env.TrackedUncrossableX D L Φ (Ω.update i out)
  | [], _, _, h₁, hP, h => by
      obtain rfl := Write.det h₁ h
      exact hP
  | (ℓ, γ) :: Ls, out₁, out, h₁, hP, h => by
      obtain ⟨out₂, h₂⟩ := read_write_exists hrW (Value.shrWrap_m117C Ls x)
      have ih := Env.TrackedUncrossableX.shrWrapAt_m163B hl hrW Ls h₁ hP h₂
      have hl₂ : (Ω.update i out₂).lookup i = some out₂ := Env.lookup_update_self hl
      exact ih.slWrap_m163B (π := ⟨i, W⟩) (.base hl₂ h₂.readback)
        (.base hl₂ (Write.overwrite h₂ h) (Env.update_update_same Ω i out₂ out).symm)

/-- **P3-X across an ARL-LIFT step** (the AL case of `Env.WalkOpen.walkP3X_m139A`): the ARL is
    inserted over `N` (`Env.TrackedUncrossableX.arlWrap_m163B`), then the shared loans one by one
    (`Env.TrackedUncrossableX.shrWrapAt_m163B`). No hypothesis beyond P3-X at the source. -/
theorem Env.PostWalkStepAL_m140D.p3X_m163B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hP3 : Env.TrackedUncrossableX D L Φ Ω) :
    Env.TrackedUncrossableX D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, Ls, α', β', τ_p', τ_c',
    X, f', -, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrW : Read root (Q ++ .field k :: P) N :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩)
  have hwW : Write root (Q ++ .field k :: P)
      (Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X N)) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  obtain ⟨out₁, hw₁⟩ := read_write_exists hrW (.activatedResLoan α' τ_p' τ_c' β' X N)
  have hP3₁ := hP3.arlWrap_m163B (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hrW) (.base hl hw₁ rfl)
  exact Env.TrackedUncrossableX.shrWrapAt_m163B hl hrW Ls hw₁ hP3₁ hwW

/-! ### Mutable borrows across the insertion of a node -/

/-- The compound node of an ARL-LIFT reads its wrapped node below the shared loans and the ARL. -/
theorem Value.arlLift_read_m163B (Ls : List (LoanId × Option Lifetime))
    (α β : Option Lifetime) (τ_p τ_c τ_f : BC.Ty) (N : Value) :
    Read (Value.shrWrap_m117C Ls (.activatedResLoan α τ_p τ_c β τ_f N))
      (loansPath_m163B Ls ++ [.loan]) N :=
  (Value.shrWrap_read_m163B Ls _).append
    (Read.cons_iff.mpr ⟨N, by simp [Value.childAt], .base rfl rfl⟩)

/-- A mutable borrow of the compound node of an ARL-LIFT lies below its wrapped node. -/
theorem Value.arlLift_mutBorrow_m163B {Ls : List (LoanId × Option Lifetime)}
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {N : Value} {S : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α₁ : Option Lifetime} {τ_p_0 τ_p₁ : BC.Ty} {w : Value}
    (h : Read (Value.shrWrap_m117C Ls (.activatedResLoan α τ_p τ_c β τ_f N)) S
      (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p₁ w)) :
    ∃ T', S = (loansPath_m163B Ls ++ [.loan]) ++ T' ∧ Read N T' (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p₁ w) := by
  rcases Value.shrWrap_read_cases_m163B Ls _ S _ h with ⟨T, rfl, hT⟩ | ⟨_, _, _, _, hc⟩
  · cases T with
    | nil => cases Read.det hT (.base rfl rfl)
    | cons e T =>
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hT
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨T, by simp, hcr⟩
        | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  · cases hc

/-- Below the wrapped node of an ARL-LIFT, nothing is visible up to folded values (the ARL stops
    it). -/
theorem Value.arlLift_not_visibleUpToFolded_m163B (Ls : List (LoanId × Option Lifetime))
    (α β : Option Lifetime) (τ_p τ_c τ_f : BC.Ty) (N : Value) (T' : PathElems) :
    ¬ (Value.shrWrap_m117C Ls (.activatedResLoan α τ_p τ_c β τ_f N)).VisibleAlongUpToFolded
      ((loansPath_m163B Ls ++ [.loan]) ++ T') := by
  rw [List.append_assoc, List.singleton_append, Value.shrWrap_visibleUpToFolded_m163B]
  simp [Value.VisibleAlongUpToFolded]

namespace Call

variable {Δ : TyVarCtx}

private theorem Path.ne_append_cons_self_m163B (π : Path) (e : PathElem) (S : PathElems) :
    π ≠ π ++ (e :: S) := by
  intro h
  have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
  have := congrArg List.length h'
  simp at this

/-- Below a node `nd` inserted at `π` over `c` (read in `nd` at `R`), the folded ancestors hiding
    a lifetime are the source's (the twin of `EnvWrite.insideFoldedHiding_insertBot`). -/
theorem EnvWrite.insideFoldedHiding_insertNd_m163B {E E' : Env} {π : Path} {c nd : Value}
    {R : PathElems} (hr : EnvRead E π c) (hw : EnvWrite E π nd E') (hnd : Read nd R c)
    {T' : PathElems} {a : Lifetime} (hi : E.InsideFoldedHiding (π ++ T') a) :
    E'.InsideFoldedHiding (π ++ (R ++ T')) a := by
  rcases hi.append_cases hr with hi | ⟨a', e, S, r, rfl, hra, hf⟩
  · exact ((hw.insideFoldedHiding_iff π (Path.ne_append_cons_self_m163B π)).mpr hi).append _
  · have h₀ := Env.InsideFoldedHiding.of_read hw.read_written (a := R ++ a') (e := e)
      (S := S) (hnd.append hra) hf
    simpa using h₀

/-- Below a node `nd` inserted at `π` whose positions below `R` are not visible up to folded
    values, no position is inside a folded value not hiding a lifetime. -/
theorem EnvWrite.not_insideFoldedNotHiding_insertNd_m163B {E E' : Env} {π : Path} {nd : Value}
    {R : PathElems} (hw : EnvWrite E π nd E')
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T')) (T' : PathElems) (a : Lifetime) :
    ¬ E'.InsideFoldedNotHiding (π ++ (R ++ T')) a := by
  intro hi
  obtain ⟨x, v, hv, hvis⟩ := hi.visiblePathUpToFolded
  obtain ⟨hl, hrd⟩ := hw.read_written
  change E'.bindings[π.pos]? = _ at hv
  have hl' : E'.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  change v.VisibleAlongUpToFolded (π.projs ++ (R ++ T')) at hvis
  exact hnv T' ((Read.visibleAlongUpToFolded_append hrd _).mp hvis).2

/-- **A mutable borrow across the insertion of a node** (the twin of `EnvWrite.insertBot_back`
    for a node `nd` whose mutable borrows lie below `R`, where it reads the old node `c`, and whose
    positions below `R` are not visible up to folded values): below the new node it is one of `E`
    with the same value, `R` shallower; elsewhere it is one of `E` whose content is the same or,
    for a borrow crossed by `π`, has `nd` written below it. -/
theorem EnvWrite.insertNd_back_m163B {E E' : Env} {π : Path} {c nd : Value} {R : PathElems}
    (hr : EnvRead E π c) (hw : EnvWrite E π nd E') (hnd : Read nd R c)
    (hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read nd S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = R ++ T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T'))
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hx : EnvRead E' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    (∃ T', q = π ++ (R ++ T') ∧
      EnvRead E (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
      (∀ a, E.InsideFoldedHiding (π ++ T') a → E'.InsideFoldedHiding q a) ∧
      (∀ a, ¬ E'.InsideFoldedNotHiding q a)) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
      ∃ w, EnvRead E q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧ Write w P₂ nd w')) := by
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hwo⟩
  · refine .inr ⟨fun e S hq => hd.1 ?_, w', hrE, .inl rfl⟩
    subst hq
    exact ⟨rfl, List.prefix_append _ _⟩
  · obtain ⟨T', rfl, hT⟩ := hb S ℓ α₀ α τ_p_0 τ_p w' hS
    refine .inl ⟨T', rfl, ?_, fun a hi => EnvWrite.insideFoldedHiding_insertNd_m163B hr hw hnd hi,
      fun a => EnvWrite.not_insideFoldedNotHiding_insertNd_m163B hw hnv T' a⟩
    obtain ⟨p, P⟩ := π
    exact EnvRead.append hr hT
  · subst hπ
    refine .inr ⟨fun e S' hq => ?_, ?_⟩
    · have := congrArg (fun π : Path => π.projs.length) hq
      change q.projs.length = (q.projs ++ S ++ e :: S').length at this
      simp only [List.length_append, List.length_cons] at this
      omega
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          cases hwo with
          | derefMutBorrow hv hp hout hw' =>
              cases hv
              cases hout
              simp only [List.cons.injEq] at hp
              obtain ⟨rfl, rfl⟩ := hp
              exact ⟨_, hold, .inr ⟨S, rfl, hw'⟩⟩
          | base hp _ => cases hp
          | var | derefBox | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan
          | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan
          | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt | ifThenElse => simp_all

variable {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}

/-- The rewrite of a folded value's field at depth, seen from the binding: `nd` written over `c`
    at `Q ++ .field k :: P` (the twin of `EnvWrite.wrapAt_insert` for any node). -/
theorem EnvWrite.fieldAt_insert_m163B {E E' : Env} {p : Nat} {Q P : PathElems} {c nd f' : Value}
    (hk : k < vs.length) (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f') :
    EnvRead E ⟨p, Q ++ .field k :: P⟩ c ∧ EnvWrite E ⟨p, Q ++ .field k :: P⟩ nd E' := by
  have hkc : Read (.adt T n false h τs vs ηs ζ φ) (.field k :: P) c :=
    Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩
  refine ⟨EnvRead.append hr hkc, ?_⟩
  obtain ⟨hl, hwr, hE⟩ := hw
  obtain ⟨hl', hrK⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  exact .base hl (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwr)
    hE

/-- **The positions of a mutable borrow across the insertion of a node in a folded value's field
    at depth** (the twin of `EnvWrite.wrapAt_back`). -/
theorem EnvWrite.fieldInsert_back_m163B {E E' : Env} {p : Nat} {Q P R : PathElems}
    {c nd f' : Value} (hk : k < vs.length)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f') (hnd : Read nd R c)
    (hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read nd S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = R ++ T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T'))
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hx : EnvRead E' ((⟨p, Q⟩ : Path) ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnvis : ¬ E'.VisiblePath ((⟨p, Q⟩ : Path) ++ S)) :
    ∃ (S' : PathElems) (w₀ : Value),
      EnvRead E ((⟨p, Q⟩ : Path) ++ S') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧
      ¬ E.VisiblePath ((⟨p, Q⟩ : Path) ++ S') ∧
      (E'.OutsideCurFrame ((⟨p, Q⟩ : Path) ++ S) → E.OutsideCurFrame ((⟨p, Q⟩ : Path) ++ S')) ∧
      (∀ a, E.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S') a →
        E'.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S) a) ∧
      (∀ a, E'.InsideFoldedNotHiding ((⟨p, Q⟩ : Path) ++ S) a →
        E.InsideFoldedNotHiding ((⟨p, Q⟩ : Path) ++ S') a) ∧
      (w = w₀ ∨ ∃ P₁ P₂, P = P₁ ++ .deref :: P₂ ∧
        Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ Write w₀ P₂ nd w) ∧
      (S' = S ∨ ∀ a, ¬ E'.InsideFoldedNotHiding ((⟨p, Q⟩ : Path) ++ S) a) := by
  obtain ⟨hrW, hwW⟩ := EnvWrite.fieldAt_insert_m163B hk hr hw hrc hwP
  have hlen : E'.curFrame.bindings.length = E.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  have hout : ∀ R₁ R' : PathElems, E'.OutsideCurFrame ⟨p, R₁⟩ → E.OutsideCurFrame ⟨p, R'⟩ := by
    intro R₁ R' ho
    unfold Env.OutsideCurFrame at ho ⊢
    rw [hlen] at ho
    exact ho
  rcases EnvWrite.insertNd_back_m163B hrW hwW hnd hb hnv hx with ⟨T', hq, hx₀, hIFH, hIFNH⟩ |
    ⟨hne, w₀, hx₀, hw₀⟩
  · have hS : S = .field k :: (P ++ (R ++ T')) := by
      have := congrArg Path.projs hq
      change Q ++ S = (Q ++ .field k :: P) ++ (R ++ T') at this
      simpa using this
    subst hS
    have hx₀' : EnvRead E ((⟨p, Q⟩ : Path) ++ PathElem.field k :: (P ++ T'))
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      change EnvRead E ⟨p, (Q ++ .field k :: P) ++ T'⟩ _ at hx₀
      change EnvRead E ⟨p, Q ++ .field k :: (P ++ T')⟩ _
      simpa using hx₀
    refine ⟨.field k :: (P ++ T'), w, hx₀', ?_, hout _ _, fun a hi => hIFH a ?_,
      fun a hi => absurd hi (hIFNH a), .inl rfl, .inr hIFNH⟩
    · exact Env.not_visiblePath_field hr k (P ++ T')
    · change E.InsideFoldedHiding ⟨p, Q ++ .field k :: (P ++ T')⟩ a at hi
      change E.InsideFoldedHiding ⟨p, (Q ++ .field k :: P) ++ T'⟩ a
      simpa using hi
  · refine ⟨S, w₀, hx₀, fun hv => hnvis ((EnvWrite.visiblePath_iff hwW _ hne).mpr hv), hout _ _,
      fun a hi => (EnvWrite.insideFoldedHiding_iff hwW _ hne).mpr hi,
      fun a hi => (EnvWrite.insideFoldedNotHiding_iff hwW _ hne).mp hi, ?_, .inl rfl⟩
    rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
    · exact .inl rfl
    · have hS : PathElem.field k :: P = S ++ .deref :: P₂ := by
        have := congrArg Path.projs hπ
        change Q ++ .field k :: P = (Q ++ S) ++ .deref :: P₂ at this
        simpa using this
      cases S with
      | nil => simp at hS
      | cons e₁ P₁ =>
          simp only [List.cons_append, List.cons.injEq] at hS
          obtain ⟨rfl, rfl⟩ := hS
          obtain ⟨K', hK', hKr⟩ := EnvRead.split (π₀ := Q) (π₁ := .field k :: P₁) hx₀
          obtain rfl := EnvRead.det hK' hr
          obtain ⟨u, hu, huP⟩ := Read.cons_iff.mp hKr
          simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hu
          subst hu
          exact .inr ⟨P₁, P₂, rfl, huP, hwr⟩

/-- **The step's crossing fact at a borrow crossed by the insertion**: a borrow crossed by the
    field path `P` and selected by `Sel` keeps the typings of its content. -/
theorem Value.WalkCrossTracked.insertCross_m163B {Θ : BC.LftCtx}
    {Sel : Lifetime → Option Lifetime → Prop} {P : PathElems} {nd f' : Value} (hk : k < vs.length)
    (hwP : Write vs[k] P nd f')
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs (vs.set k f') ηs ζ φ) (.field k :: P))
    {P₁ P₂ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w w' : Value} (hP : P = P₁ ++ .deref :: P₂)
    (h₁ : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (h₂ : Write w P₂ nd w')
    (hS : Sel α₀ α) : LLBCA.Value.CrossTransfer D Δ Θ w w' τ_p := by
  subst hP
  exact hcross (.field k :: P₁) P₂ ℓ α₀ α τ_p_0 τ_p w w' rfl
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], h₁⟩)
    (Read.cons_iff.mpr ⟨f', by simp [Value.childAt, List.getElem?_set_self hk],
      Read.write_cross_m133A h₁ hwP h₂⟩)
    hS

/-- **The pending clauses below a folded value whose field has a node inserted at depth**, from
    the source's (`EnvWrite.fieldInsert_back_m163B`), the pending positions kept: a borrow below
    the new node is in no folded value not hiding, so its live clause is typed when `α = none` and
    vacuous otherwise; a crossed borrow is retyped by the crossing fact at `Θ`. -/
theorem Env.CallerKillStepsBelowQ.of_fieldInsert_m163B {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Pd : Path → Prop} {E E' : Env} {p : Nat} {Q P R : PathElems}
    {c nd f' : Value} {Θ : BC.LftCtx} {Sel : Lifetime → Option Lifetime → Prop}
    (hk : k < vs.length) (hpre : LLBCA.Env.KillStepsOutsideQ D Δ Γ F X Pd E)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f') (hnd : Read nd R c)
    (hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read nd S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = R ++ T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T'))
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs (vs.set k f') ηs ζ φ) (.field k :: P))
    (hsel : ∀ α₀ α, α₀ ∈ F → Sel α₀ α) (hΘ : BC.Ctx.Le Θ (Γ.extend X [])) :
    Env.CallerKillStepsBelowQ D Δ Γ F X Pd E' ⟨p, Q⟩ := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx hnvis hout hF hfr hfold
  obtain ⟨S', w₀, hx₀, hnv₀, hout₀, hIFH, hIFNH, hcase, hsame⟩ :=
    EnvWrite.fieldInsert_back_m163B hk hr hw hrc hwP hnd hb hnv hx hnvis
  obtain ⟨hlive, hkill⟩ := hpre _ ℓ α₀ α τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hF hfr
    (hfold.imp_right fun hn hi => hn (hIFH α₀ hi))
  have htr : ∀ G : BC.LftCtx, BC.Ctx.Le Θ G → HasType D Δ G ∅ w₀ τ_p →
      HasType D Δ G ∅ w τ_p := by
    rcases hcase with rfl | ⟨P₁, P₂, hP, hr₁, hw₁⟩
    · exact fun _ _ h => h
    · exact Value.WalkCrossTracked.insertCross_m163B hk hwP hcross hP hr₁ hw₁ (hsel α₀ α hF)
  refine ⟨fun hc => ?_, fun ha => htr _ (hΘ.trans (BC.Ctx.Le.kill_self _ _)) (hkill ha)⟩
  rcases hlive (hc.imp_right (hIFNH α₀)) with ht | ⟨hα, hpd⟩
  · exact .inl (htr _ hΘ ht)
  · rcases hsame with rfl | hno
    · exact .inr ⟨hα, hpd⟩
    · rcases hc with rfl | hi
      · exact absurd rfl hα
      · exact absurd hi (hno α₀)

/-- **The pending carry across the insertion of a node in a folded value's field at depth**, the
    pending positions kept, the crossed borrows tracked at a depth whose frames below the current
    one contain the written binding selected by the step's crossing fact (`hL`). -/
theorem Env.KillStepsCarryQ.fieldInsert_m163B {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P R : PathElems} {c nd f' : Value}
    {Sel : Lifetime → Option Lifetime → Prop} {Pd : Nat → Path → Prop}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f') (hnd : Read nd R c)
    (hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read nd S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = R ++ T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T'))
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs (vs.set k f') ηs ζ φ) (.field k :: P))
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω))
    (hL : ∀ k' a α, a ∈ L k' → a ∉ Φ k' → Env.outOffset (k' + 1) Ω ≤ p → Sel a α) :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ Ω' Pd Pd :=
  Env.KillStepsCarryQ.one_write hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _) hK (fun _ _ h => h)
    fun k' F hF hk' π' hp hq => by
      obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
      obtain ⟨p', Q'⟩ := π'
      change Q' = Q at hq
      subst hq
      change p' + Env.outOffset k' Ω = p at hp
      by_cases hlt : p' < (Env.outFrames^[k'] Ω).curFrame.bindings.length
      · have hlt' : p' < (Env.outFrames^[k'] Ω').curFrame.bindings.length := by
          rw [EnvWrite.curFrame_length_eq hw']
          exact hlt
        intro S _ _ _ _ _ _ _ _ hout
        exact absurd hout (by unfold Env.OutsideCurFrame; exact Nat.not_le.mpr hlt')
      · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
          rw [Env.outOffset_succ_iterate]
          omega
        exact Env.CallerKillStepsBelowQ.of_fieldInsert_m163B hk hk'.toRun hr' hw' hrc hwP hnd hb
          hnv hcross
          (fun α₀ α hF₀ => hL k' α₀ α (Finset.mem_sdiff.mp (hF hF₀)).1
            (Finset.mem_sdiff.mp (hF hF₀)).2 hoff)
          (hΘ.trans (Env.hctx_thaw_le_run Ξ Ω))

/-- **The kill-steps carry across the insertion of a node in a folded value's field at depth**
    (the plain twin of `Env.KillStepsCarryQ.fieldInsert_m163B`). -/
theorem Env.KillStepsCarry.fieldInsert_m163B {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P R : PathElems} {c nd f' : Value}
    {Sel : Lifetime → Option Lifetime → Prop}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f') (hnd : Read nd R c)
    (hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read nd S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = R ++ T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T'))
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs (vs.set k f') ηs ζ φ) (.field k :: P))
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω))
    (hL : ∀ k' a α, a ∈ L k' → a ∉ Φ k' → Env.outOffset (k' + 1) Ω ≤ p → Sel a α) :
    Env.KillStepsCarry D Δ L Φ Ξ Ω Ξ Ω' := fun k' F hF hk' =>
  (Env.KillStepsCarryQ.fieldInsert_m163B (Pd := fun _ _ => False) hk hr hw hrc hwP hnd hb hnv
    hK hcross hΘ hL k' F hF (Env.CallerKillStepsQ.of_plain hk')).plain

/-- **The outer-view clauses below a folded value whose field has a node inserted at depth**, from
    the source's, a crossed borrow retyped by the crossing fact at `Θc`. -/
theorem Env.CallerKillStepsVBelow.of_fieldInsert_m163B {Pr : Lifetime → Lifetime → Prop}
    {Θ Θc : BC.LftCtx} {E E' : Env} {p : Nat} {Q P R : PathElems} {c nd f' : Value}
    {Sel : Lifetime → Option Lifetime → Prop}
    (hk : k < vs.length) (hpre : Env.CallerKillStepsV D Δ Pr Θ E)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f') (hnd : Read nd R c)
    (hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read nd S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = R ++ T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T'))
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θc Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs (vs.set k f') ηs ζ φ) (.field k :: P))
    (hsel : ∀ α₀ a, Pr α₀ a → Sel α₀ (some a)) (hΘ : BC.Ctx.Le Θc Θ) :
    Env.CallerKillStepsVBelow D Δ Pr Θ E' ⟨p, Q⟩ := by
  intro S ℓ α₀ a τ_p_0 τ_p w hx hnvis hout hP
  obtain ⟨S', w₀, hx₀, hnv₀, hout₀, -, -, hcase, -⟩ :=
    EnvWrite.fieldInsert_back_m163B hk hr hw hrc hwP hnd hb hnv hx hnvis
  have h₀ := hpre _ ℓ α₀ a τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hP
  rcases hcase with rfl | ⟨P₁, P₂, hP', hr₁, hw₁⟩
  · exact h₀
  · exact Value.WalkCrossTracked.insertCross_m163B hk hwP hcross hP' hr₁ hw₁ (hsel α₀ a hP) _
      (hΘ.trans (BC.Ctx.Le.kill_self _ _)) h₀

/-- **The outer-view kill-steps carry across the insertion of a node in a folded value's field at
    depth.** -/
theorem Env.KillStepsCarryV.fieldInsert_m163B {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P R : PathElems} {c nd f' : Value}
    {Sel : Lifetime → Option Lifetime → Prop}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f') (hnd : Read nd R c)
    (hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read nd S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = R ++ T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T'))
    (hW : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs (vs.set k f') ηs ζ φ) (.field k :: P))
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω))
    (hL : ∀ k' α₀ a, α₀ ∈ L k' → a ∈ L k' → (α₀ ∉ Φ k' ∨ a ∉ Φ k') →
      Env.outOffset (k' + 1) Ω ≤ p → Sel α₀ (some a)) :
    Env.KillStepsCarryV D Δ L Φ Ξ Ω Ξ Ω' := fun k' Z F hZ hF hk' => by
  rw [hW]
  refine Env.CallerKillStepsV.iterate_write k' hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _)
    (fun π' hp hq _ => ?_) hk'
  obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
  obtain ⟨p', Q'⟩ := π'
  change Q' = Q at hq
  subst hq
  change p' + Env.outOffset k' Ω = p at hp
  by_cases hlt : p' < (Env.outFrames^[k'] Ω).curFrame.bindings.length
  · exact Env.CallerKillStepsVBelow.of_lt_curFrame
      (by rw [EnvWrite.curFrame_length_eq hw']; exact hlt)
  · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
      rw [Env.outOffset_succ_iterate]
      omega
    exact Env.CallerKillStepsVBelow.of_fieldInsert_m163B hk hk' hr' hw' hrc hwP hnd hb hnv hcross
      (fun α₀ a hPr => hL k' α₀ a (hZ hPr.1) (hF hPr.2.1) hPr.2.2 hoff) hΘ

/-- **The outer forms across the insertion of a node in a folded value's field at depth** (the
    twin of `Env.OuterFormsCarry.outerWrapAt_oftCT`): a subject below the new node is the source's,
    `R` shallower (`EnvWrite.insertNd_back_m163B`); a subject off the written path is the source's;
    a subject crossed inside the field is retyped by the crossing fact (its hidden initial
    lifetime selected, `hselH`); one crossed above the folded value keeps its BC content. -/
theorem Env.OuterFormsCarry.fieldInsert_m163B {L : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q P R : PathElems} {c nd f' : Value}
    {Sel : Lifetime → Option Lifetime → Prop}
    (hk : k < vs.length) (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f') (hnd : Read nd R c)
    (hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read nd S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = R ++ T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T'))
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs (vs.set k f') ηs ζ φ) (.field k :: P))
    (hselH : ∀ α₀, α₀ ∈ Ω.hidden → Sel α₀ none) (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω)) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  have hctx : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  obtain ⟨hrW, hwW⟩ := EnvWrite.fieldAt_insert_m163B hk hr hw hrc hwP
  have hbc : ∀ (G : BC.LftCtx) (Α : BC.LftSet), BC.Subtype D Δ.toBC G Α
      (Value.adt T n false h τs (vs.set k f') ηs ζ φ).toBC
      (Value.adt T n false h τs vs ηs ζ φ).toBC := fun G Α => by
    rw [Value.toBC_fold_content h vs]
    exact BC.Subtype.refl' _
  have hch : ∀ β, Env.chain Ω β = Env.chain Ω' β :=
    Env.chain_congr_perm (fun x => by rw [hh]) (fun q => by rw [ha])
  have hchain : ∀ {q q' : Path} {α₀ : Lifetime},
      (∀ β, Ω.InsideFoldedHiding q β → Ω'.InsideFoldedHiding q' β) →
      Ω.InsideFoldedHidingChain q α₀ → Ω'.InsideFoldedHidingChain q' α₀ := fun hT hi =>
    Env.InsideFoldedHidingChain.transport (fun η hη => hch _ ▸ hη) hT hi
  intro k' F _ hf
  rw [hctx]
  have hreach : Ω.reach F ⊆ Ω'.reach F :=
    Env.reach_mono_of_anchors subset_rfl fun q hq => by rw [ha]; exact hq
  intro q ℓ α₀ τ_p_0 τ_p w hd hq hex hhid
  have hd₀ : k' + 1 ≤ Ω.frameDepth q.pos := by rwa [hwW.frameDepth_oe2] at hd
  have hhid₀ : α₀ ∈ Ω.hidden := by rwa [hh] at hhid
  rcases EnvWrite.insertNd_back_m163B hrW hwW hnd hb hnv hq with ⟨T', rfl, hx₀, hIFH, -⟩ |
    ⟨hne, w₀, hx₀, hcase⟩
  · exact (hf ((⟨p, Q ++ .field k :: P⟩ : Path) ++ T') ℓ α₀ τ_p_0 τ_p w hd₀ hx₀
      (fun hi => hex (hchain hIFH hi)) hhid₀).imp_right
      fun hz => Finset.union_subset_union subset_rfl hreach hz
  have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
    hex (hchain (fun β => (hwW.insideFoldedHiding_iff q hne).mpr) hi)
  refine (hf q ℓ α₀ τ_p_0 τ_p w₀ hd₀ hx₀ hex₀ hhid₀).imp (fun ht => ?_)
    fun hz => Finset.union_subset_union subset_rfl hreach hz
  rcases hcase with rfl | ⟨P₂, hπ, hwr⟩
  · exact ht
  obtain ⟨qp, qP⟩ := q
  have hπP : Q ++ .field k :: P = qP ++ .deref :: P₂ := congrArg Path.projs hπ
  have hpos : p = qp := congrArg Path.pos hπ
  subst hpos
  rcases List.append_eq_append_iff.mp hπP with ⟨a', rfl, hfa⟩ | ⟨c', rfl, hdc⟩
  · cases a' with
    | nil => simp at hfa
    | cons e₁ P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hfa
        obtain ⟨rfl, hP⟩ := hfa
        obtain ⟨K', hK', hKr⟩ := EnvRead.split (π₀ := Q) (π₁ := .field k :: P₁) hx₀
        obtain rfl := EnvRead.det hK' hr
        obtain ⟨u, hu, huP⟩ := Read.cons_iff.mp hKr
        simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hu
        subst hu
        exact Value.WalkCrossTracked.insertCross_m163B hk hwP hcross hP huP hwr
          (hselH α₀ hhid₀) _ hΘ ht
  · cases c' with
    | nil => simp at hdc
    | cons e₁ R' =>
        simp only [List.cons_append, List.cons.injEq] at hdc
        obtain ⟨rfl, rfl⟩ := hdc
        obtain ⟨m, hm, hmR⟩ := EnvRead.split (π₀ := qP) (π₁ := .deref :: R') hr
        obtain rfl := EnvRead.det hm hx₀
        obtain ⟨u, hu, huR⟩ := Read.cons_iff.mp hmR
        simp only [Value.childAt, Option.some.injEq] at hu
        subst hu
        obtain ⟨v₁, v₁', hv₁, hw₁, hw₂⟩ := Write.split hwr
        obtain rfl := Read.det hv₁ huR
        obtain rfl := Write.det hw₁ (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP)
        have hsub := Write.subtype_back_le hw₂ huR (hbc (Env.hctx Ξ.thaw Ω))
        unfold HasType at ht ⊢
        exact (hsub ∅).trans ht

end Call

/-! ### The landing invariant of the pending positions across the step -/

/-- The compound node of an ARL-LIFT is no mutable loan. -/
theorem Value.arlLift_not_loanAt_m163B (Ls : List (LoanId × Option Lifetime))
    (α β : Option Lifetime) (τ_p τ_c τ_f : BC.Ty) (N : Value) (α₀ : Lifetime) :
    ¬ (Value.shrWrap_m117C Ls (.activatedResLoan α τ_p τ_c β τ_f N)).LoanAt [] α₀ := by
  rintro (⟨vis, ℓ, a, τ, τs', hr⟩ | ⟨a, v, τ, τs', hr⟩)
  · have he := Read.det hr (.base rfl rfl)
    cases Ls with
    | nil => cases he
    | cons p Ls => cases he
  · have he := Read.det hr (.base rfl rfl)
    cases Ls with
    | nil => cases he
    | cons p Ls => cases he

/-- **A write of a node that is no mutable loan keeps the absence of a mutable loan** at a place
    not strictly below the written path. -/
theorem EnvWrite.notLoanAt_m163B {E E' : Env} {π : Path} {nd : Value}
    (hw : EnvWrite E π nd E') (hnl : ∀ α₀, ¬ nd.LoanAt [] α₀) {j : Nat} {x : String}
    {r : Value} (hb : E.bindings[j]? = some (.named x, r)) {P : PathElems}
    (hP : ∀ (e : PathElem) (S : PathElems), (⟨j, P⟩ : Path) ≠ π ++ (e :: S)) {α₁ : Lifetime}
    (hn : ¬ r.LoanAt P α₁) :
    ∃ r', E'.bindings[j]? = some (.named x, r') ∧ ¬ r'.LoanAt P α₁ := by
  have hw₀ := hw
  cases hw with
  | @base root out hl hwr hΩ =>
  subst hΩ
  obtain ⟨⟨b, r₀⟩, hget, hr0⟩ := Option.map_eq_some_iff.mp hl
  change r₀ = root at hr0
  subst hr0
  have hset := Env.bindings_update E π.pos out hget
  have hl' : (E.update π.pos out).lookup π.pos = some out := Env.lookup_update_self hl
  by_cases hj : j = π.pos
  · subst hj
    rw [hget] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨out, by
      rw [hset, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1], ?_⟩
    have hback : ∀ y, Read out P y → Read r₀ P y ∨ Read nd [] y ∨
        ∃ (S : PathElems) (old : Value), S ≠ [] ∧ Read r₀ P old ∧ Write old S nd y := by
      intro y hy
      rcases EnvWrite.read_cases hw₀ (q := ⟨π.pos, P⟩) (.base hl' hy) with
        ⟨-, hrE⟩ | ⟨S, hq, hS⟩ | ⟨S, hπ, hne, old, hold, hwo⟩
      · obtain ⟨hl'', hrd⟩ := hrE
        rw [hl] at hl''
        cases hl''
        exact .inl hrd
      · cases S with
        | nil => exact .inr (.inl hS)
        | cons e S => exact absurd hq (hP e S)
      · obtain ⟨hl'', hrd⟩ := hold
        rw [hl] at hl''
        cases hl''
        exact .inr (.inr ⟨S, old, hne, hrd, hwo⟩)
    rintro (⟨vis, ℓ, a, τ, τs', hy⟩ | ⟨a, v, τ, τs', hy⟩)
    · rcases hback _ hy with hr' | hr' | ⟨S, old, hne, -, hwo⟩
      · exact hn (.inl ⟨vis, ℓ, a, τ, τs', hr'⟩)
      · exact hnl α₁ (.inl ⟨vis, ℓ, a, τ, τs', hr'⟩)
      · cases S with
        | nil => exact hne rfl
        | cons e S =>
            cases hwo with
            | base hp _ => cases hp
            | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow
            | virtualMutLoan | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan
            | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | fieldTuple
            | fieldAdt | ifThenElse => simp_all
    · rcases hback _ hy with hr' | hr' | ⟨S, old, hne, hro, hwo⟩
      · exact hn (.inr ⟨a, v, τ, τs', hr'⟩)
      · exact hnl α₁ (.inr ⟨a, v, τ, τs', hr'⟩)
      · cases S with
        | nil => exact hne rfl
        | cons e S =>
            cases hwo with
            | base hp _ => cases hp
            | virtualMutLoan hv hp hout _ =>
                cases hout
                subst hv
                exact hn (.inr ⟨a, _, τ, τs', hro⟩)
            | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow
            | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan
            | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | fieldTuple
            | fieldAdt | ifThenElse => simp_all
  · exact ⟨r, by rw [hset, List.getElem?_set_ne (Ne.symm hj)]; exact hb, hn⟩

/-- **The landing invariant of the pending positions across the insertion of a node** that is no
    mutable loan and below which nothing is visible up to folded values: a pending borrow below
    the new node is in no folded value not hiding; elsewhere it is one of the source, and a
    landing slot of the source stays one (the inserted node is no mutable loan). -/
theorem Env.PendingLandedInv_m41w3.insert_m163B {Ω₀ Ω Ω' : Env} {π : Path} {c nd : Value}
    {R : PathElems} {Pd : Nat → Path → Prop}
    (hr : EnvRead Ω π c) (hw : EnvWrite Ω π nd Ω') (hnd : Read nd R c)
    (hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read nd S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = R ++ T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T')) (hnl : ∀ α₀, ¬ nd.LoanAt [] α₀)
    (h : Env.PendingLandedInv_m41w3 Ω₀ Ω Pd) : Env.PendingLandedInv_m41w3 Ω₀ Ω' Pd := by
  intro k q ℓ α₀ a τ_p_0 τ_p w hPd hout hx
  have hoff : Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω := Call.EnvWrite.outOffset_eq hw k
  rcases Call.EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq] at hout hx
    rcases h k q ℓ α₀ a τ_p_0 τ_p w hPd hout hx with hn | ⟨P, S, α₁, hqe, hslot⟩
    · left
      rw [heq]
      exact hn
    · refine .inr ⟨P, S, α₁, hqe, ?_⟩
      have hbj : Ω'.bindings[Call.Env.outOffset k Ω' + q.pos]? =
          Ω.bindings[Call.Env.outOffset k Ω + q.pos]? := by
        rw [← Env.iterate_outFrames_getElem?, ← Env.iterate_outFrames_getElem?, heq]
      obtain ⟨h₀, x, r₀, r, P₀, hb₀, hb₁, hs, he, hn⟩ := hslot
      refine ⟨by rw [hoff]; exact h₀, x, r₀, r, P₀, by rw [hoff]; exact hb₀, ?_, hs, he, hn⟩
      rw [hbj]
      exact hb₁
  · rcases Call.EnvWrite.insertNd_back_m163B hr' hw' hnd hb hnv hx with
      ⟨T', rfl, -, -, hIFNH⟩ | ⟨hne, w₀, hx₀, -⟩
    · exact .inl (hIFNH α₀)
    · have hout₀ : (Env.outFrames^[k] Ω).OutsideCurFrame q := by
        unfold Env.OutsideCurFrame at hout ⊢
        rw [← Call.EnvWrite.curFrame_length_eq hw']
        exact hout
      rcases h k q ℓ α₀ a τ_p_0 τ_p w₀ hPd hout₀ hx₀ with hn | ⟨P, S, α₁, hqe, hslot⟩
      · exact .inl fun hi => hn ((EnvWrite.insideFoldedNotHiding_iff hw' q hne).mp hi)
      · refine .inr ⟨P, S, α₁, hqe, ?_⟩
        obtain ⟨h₀, x, r₀, r, P₀, hb₀, hb₁, hs, he, hn⟩ := hslot
        have hb₁' : (Env.outFrames^[k] Ω).bindings[q.pos]? = some (.named x, r) := by
          rw [Env.iterate_outFrames_getElem?]
          exact hb₁
        have hP : ∀ (e : PathElem) (S' : PathElems), (⟨q.pos, P⟩ : Path) ≠ π' ++ (e :: S') := by
          intro e S' heq'
          apply hne e (S' ++ S)
          obtain ⟨qp, qP⟩ := q
          have h1 : qp = π'.pos := congrArg Path.pos heq'
          have h2 : P = π'.projs ++ e :: S' := congrArg Path.projs heq'
          change qP = P ++ S at hqe
          change (⟨qp, qP⟩ : Path) = ⟨π'.pos, π'.projs ++ e :: (S' ++ S)⟩
          rw [h1, hqe, h2]
          simp
        obtain ⟨r', hb', hn'⟩ := EnvWrite.notLoanAt_m163B hw' hnl hb₁' hP hn
        refine ⟨by rw [hoff]; exact h₀, x, r₀, r', P₀, by rw [hoff]; exact hb₀, ?_, hs, he, hn'⟩
        rw [← Env.iterate_outFrames_getElem?]
        exact hb'

/-! ### The pending carry of an ARL-LIFT step -/

/-- **The pending carry of an ARL-LIFT step** (the AL case of the former row
    `Env.ProgressOpen.walkStepQ_m41w3`, deleted in round m183A): the pending positions are kept
    (`Pd' = Pd`); the kill-steps by `Call.Env.KillStepsCarryQ.fieldInsert_m163B` (a crossed borrow tracked by the
    family is selected by the walk's gate through the tie `hTr`, and its content keeps its typings
    by the step's crossing fact), the landing invariant by
    `Env.PendingLandedInv_m41w3.insert_m163B`. -/
theorem Env.PostWalkStepAL_m140D.walkStepQ_m163B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTr : ∀ d a, a ∈ L d → a ∉ Φ d → Tr d a) {Ω₀ : Env}
    {Pd : Nat → Path → Prop} (hLI : Env.PendingLandedInv_m41w3 Ω₀ Ω Pd) :
    ∃ Pd' : Nat → Path → Prop,
      Call.Env.KillStepsCarryQ D Δ L Φ Γ Ω Γ Ω' Pd Pd' ∧ Env.PendingLandedInv_m41w3 Ω₀ Ω' Pd' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := h.carry hinv hfks
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, Ls, α', β', τ_p', τ_c',
    X, f', hcr, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have hK : Env.hctx Γ Ω = Env.hctx Γ (Ω.update i out) :=
    (Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])).symm
  have hnd := Value.arlLift_read_m163B Ls α' β' τ_p' τ_c' X N
  have hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read (Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X N)) S
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = (loansPath_m163B Ls ++ [.loan]) ++ T' ∧ Read N T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    fun _ _ _ _ _ _ _ hS => Value.arlLift_mutBorrow_m163B hS
  have hnv := Value.arlLift_not_visibleUpToFolded_m163B Ls α' β' τ_p' τ_c' X N
  obtain ⟨hrW, hwW⟩ := Call.EnvWrite.fieldAt_insert_m163B hk hrE hwE hrN hwP
  exact ⟨Pd, Call.Env.KillStepsCarryQ.fieldInsert_m163B hk hrE hwE hrN hwP hnd hb hnv hK hcr
      (Env.hctx_le_thaw Γ Ω)
      (fun k' a _ ha hn hoff => .inr (.inl ⟨k', hoff, .inl (hTr k' a ha hn)⟩)),
    hLI.insert_m163B hrW hwW hnd hb hnv (Value.arlLift_not_loanAt_m163B Ls α' β' τ_p' τ_c' X N)⟩

/-! ### The kill carry of an ARL-LIFT step, given its covers -/

/-- **The kill carry of an ARL-LIFT step, given the covers** (`hrev`, the `reveal` component of
    `Call.Env.KillCarry`, which stays owed by the row `Env.WalkOpen.walkCarry_m139A`): the
    kill-steps and the outer-view kill-steps by the insertion kit (the tracked crossed borrows are
    selected by the gate through the tie `hTr`), the frozen hidden lifetimes by
    `Call.Env.FrzCarry.walk`, the outer forms by `Call.Env.OuterFormsCarry.fieldInsert_m163B`
    (the crossed borrows with a hidden initial lifetime and no current lifetime are selected by the
    gate's last disjunct). -/
theorem Env.PostWalkStepAL_m140D.killCarry_m163B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTr : ∀ d a, a ∈ L d → a ∉ Φ d → Tr d a)
    (hrev : Call.Env.RevealCarry D Δ (fun k => L k \ Φ k) Γ Ω Γ Ω') :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := h.carry hinv hfks
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, Ls, α', β', τ_p', τ_c',
    X, f', hcr, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  have hctx : ∀ Θ : BC.LftCtx, Env.hctx Θ (Ω.update i out) = Env.hctx Θ Ω := fun Θ =>
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  have hnd := Value.arlLift_read_m163B Ls α' β' τ_p' τ_c' X N
  have hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read (Value.shrWrap_m117C Ls (.activatedResLoan α' τ_p' τ_c' β' X N)) S
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = (loansPath_m163B Ls ++ [.loan]) ++ T' ∧ Read N T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    fun _ _ _ _ _ _ _ hS => Value.arlLift_mutBorrow_m163B hS
  have hnv := Value.arlLift_not_visibleUpToFolded_m163B Ls α' β' τ_p' τ_c' X N
  have hΘ : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ.thaw Ω) := Env.hctx_le_thaw Γ Ω
  exact Call.Env.KillCarry.ofOld
    ⟨Call.Env.KillStepsCarry.fieldInsert_m163B hk hrE hwE hrN hwP hnd hb hnv (hctx Γ).symm hcr hΘ
        (fun k' a _ ha' hn hoff => .inr (.inl ⟨k', hoff, .inl (hTr k' a ha' hn)⟩)),
      hrev,
      Call.Env.FrzCarry.walk hrE (by simp [Value.IsContentContainer]) hwE
        (fun p hp => by rw [ha]; exact hp),
      .ofReal (Call.Env.KillStepsCarryV.fieldInsert_m163B hk hrE hwE hrN hwP hnd hb hnv
        (hctx Γ.thaw) hcr hΘ
        (fun k' α₀ a hα₀ haL hor hoff => by
          refine .inr (.inl ⟨k', hoff, ?_⟩)
          rcases hor with h₀ | h₁
          · exact .inl (hTr k' α₀ hα₀ h₀)
          · exact .inr ⟨a, rfl, hTr k' a haL h₁⟩)),
      Call.Env.AnchCarryP_m155I.of_envWrite_m167B hrE hwE
        (fun _ _ _ _ hrd hwr => Value.AnchRootStep_m167B.fold hrd hwr)
        (fun p hp => by rw [ha]; exact hp)⟩
    (Call.Env.OuterFormsCarry.fieldInsert_m163B hk hrE hwE hrN hwP hnd hb hnv hh ha hcr
      (fun α₀ hα₀ => .inr (.inr (.inr (.inr ⟨rfl, hα₀⟩)))) hΘ)


/-! ### The step-quantified carries, dispatched by step kind -/

/-- **P3-X across a walk step**: the ARL-LIFT case proved (`Env.PostWalkStepAL_m140D.p3X_m163B`),
    the write and gated DEAD-RIGHT-F cases from the row `Env.WalkOpen.walkP3X_m139A`. -/
theorem Env.PostWalkStep.walkP3X_m163B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.PostWalkStep D Δ Γ Tr Ω Ω') {L Φ : Nat → Finset Lifetime}
    (hP3 : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ Ω' := by
  rcases h with h | h | h
  · exact Env.WalkOpen.residue_TODO (.walkP3X_m139A hinv (.inl h) hP3)
  · exact Env.WalkOpen.residue_TODO (.walkP3X_m139A hinv (.inr h) hP3)
  · exact h.p3X_m163B hP3

/- The kill carry of a walk step (`Env.PostWalkStep.walkCarry_m163B`) is in
   `Cleanup/WalkCarry191.lean` (round m191A: its write and DEAD-RIGHT-F cases are proved there given
   the covers, and the row `Env.WalkOpen.walkCarry_m139A` owes only the covers). -/

/- The pending carry of a walk step (`Env.PostWalkStep.walkStepQ_m163B`) is in
   `Cleanup/WalkStepQ183.lean` (round m183A: its write and DEAD-RIGHT-F cases are proved there and
   the row `Env.ProgressOpen.walkStepQ_m41w3` is deleted). -/

end BorrowCheck.LLBCA

end

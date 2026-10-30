module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.ActivationEndpoint

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

def activationCurrentPrefix (res vis : Bool) (β : Option Lifetime) : PathElems :=
  if res then .loan :: reservedFuturePath vis β [.loan] else reservedFuturePath vis β [.loan]

theorem Read.activationCyclic_wrap {res vis : Bool} {ℓ : LoanId} {β₀ : Lifetime}
    {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value}
    {ηs : List Lifetime} {cut v : Value} {Q : PathElems} (hr : Read cut Q v) :
    Read (if res then
      .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) ηs
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut)
      (activationCurrentPrefix res vis β_l ++ Q) v := by
  have h := Read.reservedLoanActivation (res := res) (vis := vis) (β := β_l)
    (α := α_l) (p := p_l) (c := cut.toBC) (f := latestFuture f_l ts_l) (ηs := ηs)
    (inner := .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) f_l ts_l cut)
    (.cyclicResLoan rfl rfl hr)
  cases res with
  | false =>
      simpa only [Value.activationCyclicResLoan, activationCurrentPrefix, Bool.false_eq_true, ↓reduceIte,
        reservedFuturePath_cons (vis := vis) (β := β_l) .loan Q] using h
  | true =>
      simpa only [Value.activationCyclicResLoan, activationCurrentPrefix, ↓reduceIte,
        reservedFuturePath_cons (vis := vis) (β := β_l) .loan Q,
        List.cons_append] using h

private theorem Read.activationCyclic_origin {res vis : Bool} {ℓ : LoanId} {β₀ : Lifetime}
    {β_l α_l : Option Lifetime} {p_l f_l : BC.Value} {ts_l : List BC.Value}
    {ηs : List Lifetime} {cut v : Value} {Q : PathElems}
    (hr : Read (if res then
      .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
        (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) ηs
      else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) Q v)
    (hv : v.activationEndpoint ≠ none) :
    (Q = (if res then .loan :: reservedFuturePath vis β_l [] else reservedFuturePath vis β_l []) ∧
      v = .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) f_l ts_l cut) ∨
    ∃ R, Q = activationCurrentPrefix res vis β_l ++ R ∧ Read cut R v := by
  obtain ⟨P, hQ, hi⟩ := Read.reservedLoanActivation_payload
    (inner := .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) f_l ts_l cut)
    hr (by intro he; subst v; exact hv rfl) (by intro he; subst v; exact hv rfl)
  rcases hi.single_child (Value.single_child_of_equations (e := .loan) (inner := cut)
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
    ⟨hP, he⟩ | ⟨R, hP, hread⟩
  · subst P
    exact .inl ⟨hQ, he.symm⟩
  · refine .inr ⟨R, ?_, hread⟩
    rw [hQ, hP]
    cases res with
    | false =>
        simp only [activationCurrentPrefix, Bool.false_eq_true, ↓reduceIte,
          reservedFuturePath_cons (vis := vis) (β := β_l) .loan R]
    | true =>
        simp only [activationCurrentPrefix, ↓reduceIte,
          reservedFuturePath_cons (vis := vis) (β := β_l) .loan R, List.cons_append]

private theorem Read.activationLeaf {leaf v : Value} {P : PathElems}
    (hr : Read leaf P v) (hleaf : ∀ e, leaf.childAt e = none) : P = [] ∧ v = leaf := by
  cases P with
  | nil => exact ⟨rfl, hr.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hc
      cases hc

noncomputable def activationPath (res res_b vis : Bool) (β_l : Option Lifetime)
    (π_l : Path) (P : PathElems) (π : Path) : Path :=
  if π = π_l then π_l ++
    (if res then .loan :: reservedFuturePath vis β_l [] else reservedFuturePath vis β_l [])
  else if Path.IsPrefix π_l π then
    let Q := π.projs.drop (π_l.projs.length + 1)
    π_l ++ (activationCurrentPrefix res vis β_l ++
      (if Q = P then P ++ (if res_b then [PathElem.loan] else []) else Q))
  else π

private theorem activationPath_inside (res res_b vis : Bool) (β_l : Option Lifetime)
    (π_l : Path) (P Q : PathElems) :
    activationPath res res_b vis β_l π_l P (π_l ++ (.loan :: Q)) =
      π_l ++ (activationCurrentPrefix res vis β_l ++
        (if Q = P then P ++ (if res_b then [PathElem.loan] else []) else Q)) := by
  classical
  have hn : π_l ++ (.loan :: Q) ≠ π_l := by
    intro he
    have hlen : (π_l.projs ++ (.loan :: Q)).length = π_l.projs.length :=
      congrArg (fun p : Path => p.projs.length) he
    simp only [List.length_append, List.length_cons] at hlen
    omega
  have hp : Path.IsPrefix π_l (π_l ++ (.loan :: Q)) := ⟨rfl, ⟨_, rfl⟩⟩
  rw [activationPath, if_neg hn, if_pos hp]
  change π_l ++ (activationCurrentPrefix res vis β_l ++
    (if (π_l.projs ++ (.loan :: Q)).drop (π_l.projs.length + 1) = P then
      P ++ (if res_b then [PathElem.loan] else [])
      else (π_l.projs ++ (.loan :: Q)).drop (π_l.projs.length + 1))) = _
  simp

section Nested

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
  {π_l : Path} {P : PathElems} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
  {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
  {current cut : Value}
  (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
  (hborrow : Read current P (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
  (hcut : Write current P
    (if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
    else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) cut)
  (hto : cut.toBC = current.toBC)
  (hwrite : EnvWrite Ω π_l
    (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
    else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) Ω')

private theorem activationCut_image :
    (if res_b then
      Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
    else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).toBC := by
  cases res_b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC]
  | true => simp only [↓reduceIte, Value.toBC, BC.LftVar.monadLift_eq_ofOpt,
      BC.LftVar.ofOpt_some]

include hto in
private theorem activationRoot_image :
    (if res then Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
    else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).toBC =
      (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC := by
  cases res with
  | false =>
      cases vis with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationCyclicResLoan_toBC]
      | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationCyclicResLoan_toBC]
  | true => simp only [↓reduceIte, Value.toBC, hto]

private theorem activationCutNew_hiddenAdt :
    (if res_b then
      Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
    else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b).hiddenAdt =
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).hiddenAdt := by
  cases res_b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenAdt]
  | true => simp only [↓reduceIte, Value.hiddenAdt]

private theorem activationCutNew_hiddenOf :
    (if res_b then
      Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
    else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b).hiddenOf =
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).hiddenOf := by
  cases res_b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.hiddenOf, Value.hiddenAdt,
      Value.retained]
  | true => simp only [↓reduceIte, Value.hiddenOf, Value.hiddenAdt, Value.retained]

private theorem activationCutNew_own :
    (if res_b then
      Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
    else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b).own =
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).own := by
  cases res_b with
  | false => rfl
  | true => rfl

/-- The activated borrow is forgotten as the reserved borrow it replaces: the activated
    reserved borrow reads the same image `resBorrow α_b latest β τ_f`, the cyclic reserved
    borrow below it the mutable-borrow view `&β mut τ_f latest(τ_p, τ⃗)`, reached by the
    ExtSubtype-ReservedBorrow-Right prefix, for which `α_b` and `β_b` must not be forbidden
    in `Γ`. (Without that hypothesis the chain can only be replayed on the mutable-borrow view
    where -ReservedBorrow-Activate is not nested under a wrapper the same step introduces,
    -MutableLoan-Right / -SharedLoan-Right, which need a reflexive step
    `&β mut τ_f latest ≤ itself`, i.e. `no_forbidden` of `τ_f` and `latest(τ_p, τ⃗)`.) -/
private theorem Forgettable.of_resBorrow_activate {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    (hnf : res_b = true → Γ.NotForbidden (some α_b) ∧ Γ.NotForbidden β_b)
    (h : ForgettableU D Δ Γ μ Α Y U inside
      (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b)) :
    ForgettableU D Δ Γ μ Α Y U inside
      (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) := by
  cases h with
  | resBorrow he hbcT hbcF =>
    cases he
    cases res_b with
    | false => exact .cyclicResBorrow rfl (hbcF rfl)
    | true =>
      exact .activatedResBorrow rfl (hbcT rfl)
        (.cyclicResBorrow rfl ((hbcT rfl).mutBorrow_of_resBorrow (α := some α_b) (hnf rfl)))
  | _ => simp only [reduceCtorEq] at *

/-- The reservation and borrow lifetimes of the reserved borrow are not forbidden where its
    image is free of forbidden lifetimes. -/
private theorem resBorrow_notForbidden_of_image {Γ : BC.ExtLftCtx}
    (h : Γ.NoForbidden (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).toBC) :
    res_b = true → Γ.NotForbidden (some α_b) ∧ Γ.NotForbidden β_b := by
  intro hres
  subst hres
  simp only [Value.toBC] at h
  obtain ⟨hα, -, hβ, -⟩ := BC.ExtLftCtx.NoForbidden.resBorrow_parts h
  simp only [BC.LftVar.toFree?_monadLift] at hα hβ
  exact ⟨hα, hβ⟩

/-- The reservation and borrow lifetimes of the reserved borrow are not forbidden in a context
    whose forbidden lifetimes lie in a set `K` avoiding them. -/
private theorem resBorrow_notForbidden_of_subset {Γ : BC.ExtLftCtx} {K : Finset Lifetime}
    (hαK : α_b ∉ K) (hβK : ∀ b, β_b = some b → b ∉ K) (hΓK : Γ.forbidden ⊆ K) :
    res_b = true → Γ.NotForbidden (some α_b) ∧ Γ.NotForbidden β_b := by
  intro _
  refine ⟨fun a ha hf => ?_, fun a ha hf => hβK a ha (hΓK hf)⟩
  cases ha
  exact hαK (hΓK hf)

/-- Forgettable-Adt's field contexts forbid at most what their parent forbids. -/
private theorem forbidden_fieldCtx_subset {Γ : BC.ExtLftCtx} {K : Finset Lifetime}
    (c : List BC.LftOptConstraint) (cons : Bool) (hΓK : Γ.forbidden ⊆ K) :
    ((Γ.extendC c).withConsumed (if cons then (Γ.extendC c).consumed else ∅)).forbidden ⊆ K := by
  intro a ha
  apply hΓK
  cases cons with
  | false =>
    simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC,
      BC.ExtLftCtx.extend, Bool.false_eq_true, ↓reduceIte, Finset.union_empty,
      Finset.mem_inter] at ha
    exact Finset.mem_union_left _ ha.1
  | true =>
    simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC,
      BC.ExtLftCtx.extend, ↓reduceIte, Finset.mem_union, Finset.mem_inter] at ha ⊢
    rcases ha with ha | ha
    case inl => exact Or.inl ha.1
    case inr => exact Or.inr ha

/-- Every positional typing of the reserved borrow is one of the activated borrow replacing
    it: a reserved borrow is only typed by HasType-Exact, -Tail and -Bot, which read its
    image, hidden lifetimes, list and forgettability, all kept by the activation. -/
private theorem HasTypeY.of_resBorrow_activate {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (hv : v = .resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b)
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    HasTypeY D Δ Γ Α Y U
      (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) τ := by
  induction h with
  | exact htgt hY hnf =>
    subst hv
    refine .exact (htgt.trans activationCut_image.symm) ?_ (activationCut_image ▸ hnf)
    rw [activationCutNew_hiddenOf, activationCutNew_own]
    exact hY
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    refine .tail (ih hv) hch hY hU hU₁ (fun hne => ?_) hcons hnf
    obtain ⟨ηs, hb, _⟩ := hbind hne
    subst hv
    cases hb with
    | deadMutBorrow h => cases h
    | activatedResLoan h => cases h
  | bot htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    subst hv
    refine .bot htgt hY (by rw [activationCutNew_hiddenOf]; exact hYh) hc
      (activationCut_image ▸ hch) hxf hcompat ?_ ?_ (activationCut_image ▸ hnf)
    · show ForgettableU D Δ _ none _ (Value.hiddenOf _) (Value.hiddenOf _) false _
      rw [activationCutNew_hiddenOf]
      exact Forgettable.of_resBorrow_activate
        (resBorrow_notForbidden_of_image (ℓ := ℓ) (α₀ := α₀) (p_b := p_b) (ts_b := ts_b)
          (β₀ := β₀) (f_b_0 := f_b_0) (f_b := f_b) (BC.ExtLftCtx.noForbidden_ext _ _)) hf
    unfold CompatType at hct ⊢
    rw [activationCut_image]
    exact hct
  | tuple hsrc => cases hv.symm.trans hsrc
  | cons hsrc => cases hv.symm.trans hsrc
  | fold hsrc => cases hv.symm.trans hsrc
  | cyclicMutBorrow hsrc => cases hv.symm.trans hsrc
  | mutBorrow hsrc => cases hv.symm.trans hsrc
  | resLoan hsrc => cases hv.symm.trans hsrc
  | shrLoanHidden hsrc => cases hv.symm.trans hsrc
  | ghost hsrc => cases hv.symm.trans hsrc
  | box hsrc => cases hv.symm.trans hsrc
  | ifThenElseTrue hsrc => cases hv.symm.trans hsrc
  | ifThenElseFalse hsrc => cases hv.symm.trans hsrc

include hborrow hcut in
private theorem activationCut_hiddenAdt : cut.hiddenAdt = current.hiddenAdt :=
  hcut.hiddenAdt_congr hborrow activationCutNew_hiddenAdt

include hborrow hcut in
private theorem activationRoot_hiddenAdt :
    (if res then Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
    else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).hiddenAdt =
      (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).hiddenAdt := by
  have hc := activationCut_hiddenAdt hborrow hcut
  have hv : (Value.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).hiddenAdt =
      cut.hiddenAdt := by
    unfold Value.activationCyclicResLoan Value.reservedFutureView
    split
    · simp only [Value.hiddenAdt]
    · simp only [Value.hiddenAdt]
  cases res with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hv, hc, Value.hiddenAdt]
  | true => simp only [↓reduceIte, Value.hiddenAdt, hv, hc]

private theorem activationCutNew_retained :
    (if res_b then
      Value.activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
    else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b).retained =
      (Value.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b).retained := by
  cases res_b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.retained]
  | true => simp only [↓reduceIte, Value.retained]

include hborrow hcut in
private theorem activationCut_retained : cut.retained = current.retained :=
  hcut.retained_congr hborrow activationCutNew_retained

include hborrow hcut in
private theorem activationCut_hiddenOf : cut.hiddenOf = current.hiddenOf := by
  simp only [Value.hiddenOf, activationCut_hiddenAdt hborrow hcut,
    activationCut_retained hborrow hcut]

include hborrow hcut in
private theorem activationRoot_retained :
    (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).retained ≤
    (if res then Value.activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
      (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
    else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).retained := by
  have hc := activationCut_retained hborrow hcut
  have hv : (Value.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut).retained =
      cut.retained := by
    unfold Value.activationCyclicResLoan Value.reservedFutureView
    split
    · simp only [Value.retained]
    · simp only [Value.retained]
  cases res with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hv, hc, Value.retained, le_refl]
  | true =>
      simp only [↓reduceIte, Value.retained, hv, hc]
      exact Multiset.le_add_right _ _

include hborrow hcut in
private theorem activationCut_origin {Q : PathElems} {v : Value}
    (hr : Read cut Q v) (hv : v.activationEndpoint ≠ none) :
    (Q = P ++ (if res_b then [PathElem.loan] else []) ∧
      v = .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) ∨
    ∃ before, Read current Q before ∧ before.activationEndpoint = v.activationEndpoint ∧ ¬ P <+: Q := by
  rcases hcut.read_cases hr with ⟨hd, hs⟩ | ⟨R, hQ, hs⟩ | ⟨R, hP, hn, old, hs, hw⟩
  · exact .inr ⟨v, hs, rfl, hd.1⟩
  · cases res_b with
    | false =>
        obtain ⟨rfl, he⟩ := hs.activationLeaf (by
          intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        exact .inl ⟨hQ, he⟩
    | true =>
        rcases hs.single_child (Value.single_child_of_equations (e := .loan)
            (inner := .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
            (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
          ⟨hR, he⟩ | ⟨S, hR, hi⟩
        · subst v
          exact (hv rfl).elim
        · obtain ⟨rfl, he⟩ := hi.activationLeaf (by
            intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          exact .inl ⟨by simp only [hQ, hR, ↓reduceIte], he⟩
  · have hi : Read old R (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b) := by
      rw [hP] at hborrow
      obtain ⟨root, hroot, hi⟩ := hborrow.split
      have he := hroot.det hs
      subst root
      exact hi
    refine .inr ⟨old, hs, (hw.activationEndpoint_eq hi activationCut_image activationCutNew_hiddenAdt
      activationCutNew_retained hn).symm, ?_⟩
    intro hp
    have hlen := hp.length_le
    rw [hP, List.length_append] at hlen
    have hz : R.length = 0 := by omega
    exact hn (List.length_eq_zero_iff.mp hz)

include hborrow hcut in
private theorem activationCut_target {Q : PathElems} {v : Value}
    (hr : Read current Q v) (hv : v ≠ .resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b) :
    ∃ after, Read cut Q after ∧ Value.EndpointGrows v after := by
  apply hcut.activationEndpoint_outside hborrow activationCut_image activationCutNew_hiddenAdt
      activationCutNew_retained.ge hr
  rintro ⟨S, rfl⟩
  obtain ⟨root, hroot, hi⟩ := hr.split
  have he := hroot.det hborrow
  subst root
  exact hv (hi.activationLeaf (by
    intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2

include hwrite in
theorem Env.activateCyclic_ownLoan :
    EnvRead Ω' (π_l ++ (if res then .loan :: reservedFuturePath vis β_l []
      else reservedFuturePath vis β_l []))
      (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) f_l ts_l cut) := by
  exact hwrite.read_written.append (Read.reservedLoanActivation (.base rfl rfl))

include hcut hwrite in
theorem Env.activateCyclic_ownBorrow :
    EnvRead Ω' (π_l ++ (activationCurrentPrefix res vis β_l ++
      (P ++ (if res_b then [PathElem.loan] else []))))
      (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) := by
  have hb : Read cut (P ++ (if res_b then [PathElem.loan] else []))
      (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) := by
    cases res_b with
    | false => exact hcut.readback.append (.base rfl rfl)
    | true => exact hcut.readback.append (.activatedResBorrow rfl rfl (.base rfl rfl))
  exact hwrite.read_written.append hb.activationCyclic_wrap

include hloan hborrow hcut hto hwrite in
private theorem activationEndpoint_cases {π : Path} {v : Value}
    (hr : EnvRead Ω' π v) (hv : v.activationEndpoint ≠ none) :
    (π = π_l ++ (if res then .loan :: reservedFuturePath vis β_l []
      else reservedFuturePath vis β_l []) ∧
      v = .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) f_l ts_l cut) ∨
    (π = π_l ++ (activationCurrentPrefix res vis β_l ++ (P ++ (if res_b then [PathElem.loan] else []))) ∧
      v = .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) ∨
    (∃ before, EnvRead Ω π before ∧ Value.EndpointGrows before v ∧
      ¬ Path.IsPrefix π_l π) ∨
    ∃ Q before, π = π_l ++ (activationCurrentPrefix res vis β_l ++ Q) ∧ Read current Q before ∧
      Value.EndpointGrows before v ∧ ¬ P <+: Q := by
  rcases hwrite.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · exact .inr (.inr (.inl ⟨v, hs, .refl v, hd.1⟩))
  · rcases hs.activationCyclic_origin hv with ⟨hQ, he⟩ | ⟨R, hQ, hi⟩
    · exact .inl ⟨by rw [hπ, hQ], he⟩
    · rcases activationCut_origin hborrow hcut hi hv with ⟨hR, he⟩ | ⟨before, ho, he, hn⟩
      · exact .inr (.inl ⟨by rw [hπ, hQ, hR], he⟩)
      · exact .inr (.inr (.inr ⟨R, before, by rw [hπ, hQ], ho, .of_eq he, hn⟩))
  · have hi := EnvRead.inside_from_prefix hs hloan hπ
    refine .inr (.inr (.inl ⟨old, hs,
      hw.activationEndpoint_grows hi (activationRoot_image hto)
        (activationRoot_hiddenAdt hborrow hcut) (activationRoot_retained hborrow hcut) hn, ?_⟩))
    intro hp
    have hlen := hp.2.length_le
    have he : π_l.projs.length = (π.projs ++ Q).length := congrArg (fun p : Path => p.projs.length) hπ
    simp only [List.length_append] at he
    have hz : Q.length = 0 := by omega
    exact hn (List.length_eq_zero_iff.mp hz)

include hloan hborrow hcut hto hwrite in
theorem Env.activateCyclic_endpoint_origin {π : Path} {v : Value}
    (hr : EnvRead Ω' π v) (hv : v.activationEndpoint ≠ none) :
    v = .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) f_l ts_l cut ∨
    v = .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b ∨
    ∃ π₀ before, EnvRead Ω π₀ before ∧ Value.EndpointGrows before v := by
  rcases activationEndpoint_cases hloan hborrow hcut hto hwrite hr hv with
    ⟨hπ, he⟩ | ⟨hπ, he⟩ | ⟨before, hs, he, hn⟩ | ⟨Q, before, hπ, hs, he, hn⟩
  · exact .inl he
  · exact .inr (.inl he)
  · exact .inr (.inr ⟨π, before, hs, he⟩)
  · exact .inr (.inr ⟨π_l ++ (.loan :: Q), before, hloan.append (.resLoan rfl rfl hs), he⟩)

include hloan hborrow hcut hto hwrite in
theorem Env.activateCyclic_endpoint_target {π : Path} {v : Value}
    (hr : EnvRead Ω π v)
    (hnl : v ≠ .resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
    (hnb : v ≠ .resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b) :
    ∃ π' after, EnvRead Ω' π' after ∧ Value.EndpointGrows v after := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hnl
    obtain ⟨after, ht, he⟩ := activationCut_target hborrow hcut hi hnb
    exact ⟨π_l ++ (activationCurrentPrefix res vis β_l ++ Q), after,
      hwrite.read_written.append ht.activationCyclic_wrap, he⟩
  · obtain ⟨after, ht, he⟩ := hwrite.activationEndpoint_outside hloan (activationRoot_image hto)
      (activationRoot_hiddenAdt hborrow hcut) (activationRoot_retained hborrow hcut) hr hp
    exact ⟨π, after, ht, he⟩

private theorem activationEndpoint_nonempty {v : Value} {side : Bool} {k : LoanId}
    (hi : v.reservedSideId side = some k) : v.activationEndpoint ≠ none := by
  intro he
  cases v with
  | ifThenElse =>
      simp only [Value.reservedSideId, Value.loanId, Value.mutBorrowId, ite_self, reduceCtorEq] at hi
  | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | shrLoan | resLoan
  | resBorrow | cyclicResLoan | cyclicResBorrow => simp only [Value.activationEndpoint, reduceCtorEq] at he
  | lit | var | tuple | box | adt | bot | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow
  | deadShrBorrow | activatedResBorrow | activatedResLoan | fnPtr | ghost =>
      simp only [Value.reservedSideId, Value.loanId, Value.mutBorrowId, ite_self, reduceCtorEq] at hi

private theorem activationEndpoint_owner {v w : Value} {side : Bool}
    (he : v.activationShape = w.activationShape) :
    v.reservedSideId side = w.reservedSideId side := by
  cases side with
  | false => exact Value.activationEndpoint_borrowId he
  | true => exact Value.activationEndpoint_loanId he

include hloan hborrow hcut hto hwrite in
theorem activation_owner_origin {π : Path} {v : Value} {side : Bool} {k : LoanId}
    (hr : EnvRead Ω' π v) (hi : v.reservedSideId side = some k) :
    ∃ π₀ before, EnvRead Ω π₀ before ∧ before.reservedSideId side = some k ∧
      π = activationPath res res_b vis β_l π_l P π₀ := by
  rcases activationEndpoint_cases hloan hborrow hcut hto hwrite hr (activationEndpoint_nonempty hi) with
    ⟨hπ, he⟩ | ⟨hπ, he⟩ | ⟨before, hs, he, hn⟩ | ⟨Q, before, hπ, hs, he, hn⟩
  · subst v
    refine ⟨π_l, _, hloan, ?_, ?_⟩
    · simpa only [Value.reservedSideId, Value.loanId, Value.mutBorrowId] using hi
    · simpa only [activationPath, if_true] using hπ
  · subst v
    refine ⟨π_l ++ (.loan :: P), _, hloan.append (.resLoan rfl rfl hborrow), ?_, ?_⟩
    · simpa only [Value.reservedSideId, Value.loanId, Value.mutBorrowId] using hi
    · simpa only [activationPath_inside, if_true] using hπ
  · refine ⟨π, before, hs, (activationEndpoint_owner he.1).trans hi, ?_⟩
    have hne : π ≠ π_l := by
      rintro rfl
      exact hn ⟨rfl, List.prefix_rfl⟩
    simp only [activationPath, if_neg hne, if_neg hn]
  · refine ⟨π_l ++ (.loan :: Q), before, hloan.append (.resLoan rfl rfl hs),
      (activationEndpoint_owner he.1).trans hi, ?_⟩
    have hne : Q ≠ P := by
      rintro rfl
      exact hn List.prefix_rfl
    simpa only [activationPath_inside, if_neg hne] using hπ

include hloan hborrow hcut hto hwrite in
theorem Env.activateCyclic_ownerUnique (hwf : Env.WellFormed D Δ Γ Ω true) (side : Bool) :
    ∀ {π π' k v w}, EnvRead Ω' π v → EnvRead Ω' π' w →
      v.reservedSideId side = some k → w.reservedSideId side = some k → π' = π := by
  intro π π' k v w hr hr' hi hi'
  obtain ⟨π₀, before, hs, hid, he⟩ := activation_owner_origin hloan hborrow hcut hto hwrite hr hi
  obtain ⟨π₁, before', hs', hid', he'⟩ := activation_owner_origin hloan hborrow hcut hto hwrite hr' hi'
  have hsource : π₁ = π₀ := by
    cases side with
    | false => exact hwf.borrowUnique hs hs' hid hid'
    | true => exact hwf.loanUnique hs hs' hid hid'
  rw [he', hsource, ← he]

include hloan hborrow hcut hto hwrite in
theorem Env.activateCyclic_mlToMb (hwf : Env.WellFormed D Δ Γ Ω true) :
    ∀ {π visible k a₀ a f ts}, EnvRead Ω' π (.mutLoan visible k a₀ a f ts) →
      ∃ π_b b₀ b p₀ p c, EnvRead Ω' π_b (.mutBorrow k b₀ b p₀ p c) ∧
        relatedMutb D Δ Γ a₀ b₀ f p := by
  intro π visible k a₀ a f ts hr
  rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr (by simp [Value.activationEndpoint]) with
    he | he | ⟨π₀, before, hs, he⟩
  · cases he
  · cases he
  · have he := Value.activationEndpoint_mutLoan he.1
    subst before
    obtain ⟨π_b, b₀, b, p₀, p, c, hb, hrel⟩ := hwf.mlToMb hs
    obtain ⟨π', after, ht, he⟩ := Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hb
      (by intro he; cases he) (by intro he; cases he)
    obtain ⟨c', rfl, htype⟩ := Value.activationEndpoint_mutBorrow he.1.symm
    exact ⟨π', b₀, b, p₀, p, c', ht, hrel⟩

include hloan hborrow hcut hto hwrite in
theorem Env.activateCyclic_mbToMl (hwf : Env.WellFormed D Δ Γ Ω true) :
    ∀ {π k b₀ b p₀ p c}, EnvRead Ω' π (.mutBorrow k b₀ b p₀ p c) →
      ∃ π_l visible a₀ a f ts, EnvRead Ω' π_l (.mutLoan visible k a₀ a f ts) ∧
        relatedMutb D Δ Γ a₀ b₀ f p := by
  intro π k b₀ b p₀ p c hr
  rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr (by simp [Value.activationEndpoint]) with
    he | he | ⟨π₀, before, hs, he⟩
  · cases he
  · cases he
  · obtain ⟨c₀, rfl, htype⟩ := Value.activationEndpoint_mutBorrow he.1
    obtain ⟨π_l, visible, a₀, a, f, ts, hl, hrel⟩ := hwf.mbToMl hs
    obtain ⟨π', after, ht, he⟩ := Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hl
      (by intro he; cases he) (by intro he; cases he)
    have he := Value.activationEndpoint_mutLoan he.1.symm
    subst after
    exact ⟨π', visible, a₀, a, f, ts, ht, hrel⟩

include hloan hborrow hcut hto hwrite in
theorem Env.activateCyclic_cmlToCmb (hwf : Env.WellFormed D Δ Γ Ω true) :
    ∀ {π visible k Α' a f ts}, EnvRead Ω' π (.cyclicMutLoan visible k Α' a f ts) →
      ∃ π_b b p₀ p t₀ t c, EnvRead Ω' π_b (.cyclicMutBorrow k Α' b p₀ p t₀ t c) ∧
        BC.Compat D t f := by
  intro π visible k A a f ts hr
  rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr (by simp [Value.activationEndpoint]) with
    he | he | ⟨π₀, before, hs, he⟩
  · cases he
  · cases he
  · have he := Value.activationEndpoint_cyclicMutLoan he.1
    subst before
    obtain ⟨π_b, b, p₀, p, t₀, t, c, hb, htype⟩ := hwf.cmlToCmb hs
    obtain ⟨π', after, ht, he⟩ := Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hb
      (by intro he; cases he) (by intro he; cases he)
    obtain ⟨c', rfl, -⟩ := Value.activationEndpoint_cyclicMutBorrow he.1.symm
    exact ⟨π', b, p₀, p, t₀, t, c', ht, htype⟩

include hloan hborrow hcut hto hwrite in
theorem Env.activateCyclic_cmbToCml (hwf : Env.WellFormed D Δ Γ Ω true) :
    ∀ {π k Α' b p₀ p t₀ t c}, EnvRead Ω' π (.cyclicMutBorrow k Α' b p₀ p t₀ t c) →
      ∃ π_l visible a f ts, EnvRead Ω' π_l (.cyclicMutLoan visible k Α' a f ts) ∧
        BC.Compat D t f := by
  intro π k A b p₀ p t₀ t c hr
  rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr (by simp [Value.activationEndpoint]) with
    he | he | ⟨π₀, before, hs, he⟩
  · cases he
  · cases he
  · obtain ⟨c₀, rfl, -⟩ := Value.activationEndpoint_cyclicMutBorrow he.1
    obtain ⟨π_l, visible, a, f, ts, hl, htype⟩ := hwf.cmbToCml hs
    obtain ⟨π', after, ht, he⟩ := Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hl
      (by intro he; cases he) (by intro he; cases he)
    have he := Value.activationEndpoint_cyclicMutLoan he.1.symm
    subst after
    exact ⟨π', visible, a, f, ts, ht, htype⟩

include hloan hborrow hcut hto hwrite in
private theorem activation_foreign_loan {π : Path} {v : Value} {k : LoanId}
    (hwf : Env.WellFormed D Δ Γ Ω true) (hr : EnvRead Ω' π v) (hi : v.loanId = some k)
    (hne : v ≠ .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) f_l ts_l cut) : k ≠ ℓ := by
  rintro rfl
  have hown := Env.activateCyclic_ownLoan hwrite
  have he := Env.activateCyclic_ownerUnique hloan hborrow hcut hto hwrite hwf true hown hr rfl hi
  rw [he] at hr
  exact hne (hr.det hown)

include hloan hborrow hcut hto hwrite in
private theorem activation_foreign_borrow {π : Path} {v : Value} {k : LoanId}
    (hwf : Env.WellFormed D Δ Γ Ω true) (hr : EnvRead Ω' π v) (hi : v.mutBorrowId = some k)
    (hne : v ≠ .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) : k ≠ ℓ := by
  rintro rfl
  have hown := Env.activateCyclic_ownBorrow hcut hwrite
  have he := Env.activateCyclic_ownerUnique hloan hborrow hcut hto hwrite hwf false hown hr rfl hi
  rw [he] at hr
  exact hne (hr.det hown)

include hloan hborrow hcut hto hwrite in
/-- The reserved pairs after activating a cyclic reserved borrow. The forgettabilities along the
    write are transported in the contexts of `has_type(current, τ_p)`, which forbid only hidden
    lifetimes of `current`; the reservation and borrow lifetimes of the reserved borrow avoid
    them (`hαK`, `hβK`). -/
theorem Env.activateCyclic_reservedPairs (hwf : Env.WellFormed D Δ Γ Ω true)
    (hcurrent : HasType D Δ Γ ∅ current p_b)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f_b f_l)
    (hcontents : Ω'.CyclicContents D Δ Γ)
    (hαK : α_b ∉ current.hiddenOf) (hβK : ∀ b, β_b = some b → b ∉ current.hiddenOf) :
    Ω'.ReservedPairs D Δ Γ := by
  have hαK' : α_b ∉ current.hiddenOf.toFinset := fun h => hαK (Multiset.mem_toFinset.mp h)
  have hβK' : ∀ b, β_b = some b → b ∉ current.hiddenOf.toFinset :=
    fun b hb h => hβK b hb (Multiset.mem_toFinset.mp h)
  have htype : HasType D Δ Γ ∅ cut p_b :=
    HasType.write_congr_in (Ok := fun u Q =>
        Read u Q (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
      activationCut_image activationCutNew_hiddenAdt activationCutNew_retained
      (fun ht => HasTypeY.of_resBorrow_activate rfl ht) (fun hok hc => hok.after_child hc)
      current.hiddenOf.toFinset
      (fun hΓK _ hr hw hf =>
        ForgettableU.write_in (R := fun Γ' => Γ'.forbidden ⊆ current.hiddenOf.toFinset)
          (fun c cons hR => forbidden_fieldCtx_subset c cons hR) hw hr activationCut_image
          activationCutNew_hiddenAdt activationCutNew_retained
          (fun hR hf' => Forgettable.of_resBorrow_activate
            (resBorrow_notForbidden_of_subset hαK' hβK' hR) hf') hΓK hf)
      hcurrent subset_rfl hborrow hborrow hcut
  constructor
  · intro π reserved visible k a₀ b₀ b a p f ts c hr
    have hne := activation_foreign_loan hloan hborrow hcut hto hwrite hwf hr rfl (by intro he; cases he)
    rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr (by simp [Value.activationEndpoint]) with
      he | he | ⟨π₀, before, hs, he⟩
    · cases he
    · cases he
    · obtain ⟨c₀, rfl, hc⟩ := Value.activationEndpoint_resLoan he.1
      obtain ⟨π_b, res_b₀, a_b, b_b, p', f₀', f', ts', hb, hp, hf⟩ := hwf.rlToRb hs
      obtain ⟨π', after, ht, he⟩ := Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hb
        (by intro he; cases he)
        (by intro he; exact hne (Value.resBorrow.inj he).2.1)
      have he := Value.activationEndpoint_resBorrow he.1.symm
      subst after
      exact ⟨π', res_b₀, a_b, b_b, p', f₀', f', ts', ht, hp, hf⟩
  · intro π res_b₀ k a₀ a b₀ b p f₀ f ts hr
    have hne := activation_foreign_borrow hloan hborrow hcut hto hwrite hwf hr rfl (by intro he; cases he)
    rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr (by simp [Value.activationEndpoint]) with
      he | he | ⟨π₀, before, hs, he⟩
    · cases he
    · cases he
    · have he := Value.activationEndpoint_resBorrow he.1
      subst before
      obtain ⟨π_l, reserved, visible, a_l, b_l, p', f', ts', c, hl, hp, hf⟩ := hwf.rbToRl hs
      obtain ⟨π', after, ht, he⟩ := Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hl
        (by intro he; exact hne (Value.resLoan.inj he).2.1)
        (by intro he; cases he)
      obtain ⟨c', rfl, hc⟩ := Value.activationEndpoint_resLoan he.1.symm
      exact ⟨π', reserved, visible, a_l, b_l, p', f', ts', c', ht, hp, hf⟩
  · intro π visible k A b₀ b f ts c hr
    rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr (by simp [Value.activationEndpoint]) with
      he | he | ⟨π₀, before, hs, he⟩
    · cases he
      exact ⟨_, β_b, f_b_0, f_b, p_b, ts_b, Env.activateCyclic_ownBorrow hcut hwrite,
        ⟨p_b, htype, .refl rfl⟩, hfuture⟩
    · cases he
    · obtain ⟨c₀, rfl, hc⟩ := Value.activationEndpoint_cyclicResLoan he.1
      obtain ⟨π_b, b_b, f₀', f', p, ts', hb, htype₀, hf⟩ := hwf.crlToCrb hs
      obtain ⟨π', after, ht, he⟩ := Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hb
        (by intro he; cases he) (by intro he; cases he)
      have he := Value.activationEndpoint_cyclicResBorrow he.1.symm
      subst after
      -- the activation write keeps the retained value's image
      have hwk := (Env.wellFormed_read_at hwf.bindingsWf hs hwf.declsWf).2.2.2.1.weak hwf.declsWf
      have hcc : CompatType D c p := by
        have h₀ := HasType.reservedCompat hwf.declsWf hwk htype₀
        unfold CompatType at h₀ ⊢
        rwa [← hc]
      exact ⟨π', b_b, f₀', f', p, ts', ht, CompatType.reservedPayload hcc, hf⟩
  · intro π k A b₀ b f₀ f p ts hr
    rcases Env.activateCyclic_endpoint_origin hloan hborrow hcut hto hwrite hr (by simp [Value.activationEndpoint]) with
      he | he | ⟨π₀, before, hs, he⟩
    · cases he
    · cases he
      exact ⟨_, vis && β_l.isSome, β_l.getD β₀, f_l, ts_l, cut,
        Env.activateCyclic_ownLoan hwrite, ⟨p_b, htype, .refl rfl⟩, hfuture⟩
    · have he := Value.activationEndpoint_cyclicResBorrow he.1
      subst before
      obtain ⟨π_l, visible, b_l, f', ts', c, hl, htype₀, hf⟩ := hwf.crbToCrl hs
      obtain ⟨π', after, ht, he⟩ := Env.activateCyclic_endpoint_target hloan hborrow hcut hto hwrite hl
        (by intro he; cases he) (by intro he; cases he)
      obtain ⟨c', rfl, hc⟩ := Value.activationEndpoint_cyclicResLoan he.1.symm
      -- the activation write keeps the retained value's image
      have hwk := (Env.wellFormed_read_at hwf.bindingsWf hl hwf.declsWf).2.2.2.1.weak hwf.declsWf
      have hcc : CompatType D c' p := by
        have h₀ := HasType.reservedCompat hwf.declsWf hwk htype₀
        unfold CompatType at h₀ ⊢
        rwa [hc]
      exact ⟨π', visible, b_l, f', ts', c', ht, CompatType.reservedPayload hcc, hf⟩
  · exact hcontents.2

end Nested

end BorrowCheck.LLBCA

end

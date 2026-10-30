/-
  BorrowCheck.LLBCA.Proofs.Typing.SegLive — the segments of the logical reads of
  `hidden_constraints_valid` (`doc/Proofs/llbca.typ`, § Lifetime contexts) whose path conditions
  hold for a live lifetime, along the end-lifetime transforms (Lean-only).

  `Value.SegLive Γk source target`: every segment below `source` ending at a key
  (`Value.SegKey Γk ℓk`: an ADT value, a cyclic mutable loan, a cyclic reserved borrow, or the
  shared loan `ℓk` while its lifetime is not dead) whose path conditions hold for a lifetime live
  in `Γk` has an image below `target`, ending at the corresponding key, whose path conditions hold
  whenever the source segment's do. The end-lifetime transforms only rewrite values below a
  mutable borrow or a reserved loan whose initial lifetime is dead (never entered by such a
  segment), the leaves which are not keys (mutable loans given back), dead shared loans, and
  subtyped values (`Subtype.segTargets`). The relation is the proof-internal field `segLive` of
  the end-lifetime transform structures; it transports the positional bounds
  `Value.BoundAtLoan` (`Value.BoundAtLoan.relocateLive`). Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeHiddenSeg

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Lean-only: a cyclic reserved borrow has a live initial lifetime: a logical read for a live
    lifetime `λ` only jumps through it when `λ ≤ β₀`. Proof-only. -/
def Value.KeyLive (Γk : BC.LftCtx) (w : Value) : Prop :=
  ∀ ℓ Α β₀ β τ_f_0 τ_f τ_p τs, w = .cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs →
    BC.LftLive Γk β₀

/-- The image of a key with a live initial lifetime has it too. -/
theorem Value.KeyLive.image {Γk : BC.LftCtx} {ℓk : LoanId} {w w' : Value}
    (hk : Value.SegKey Γk ℓk w w') (h : Value.KeyLive Γk w) : Value.KeyLive Γk w' := by
  intro ℓ Α β₀ β τ_f_0 τ_f τ_p τs heq
  subst heq
  cases w with
  | cyclicResBorrow ℓ₁ Α₁ β₁ b₁ f₀ f₁ p₁ ts₁ =>
      obtain ⟨_, _, _, _, _, _, heq⟩ := hk
      cases heq
      exact h _ _ _ _ _ _ _ _ rfl
  | adt =>
      obtain ⟨_, _, _, _, _, _, heq⟩ := hk
      cases heq
  | cyclicMutLoan =>
      obtain ⟨_, _, _, _, _, heq⟩ := hk
      cases heq
  | shrLoan =>
      obtain ⟨_, _, _, _, _, heq, _⟩ := hk
      cases heq
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
  | cyclicMutBorrow | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan | box | bot
  | fnPtr | ifThenElse =>
      exact hk.elim

/-- Lean-only: the segments below `source` ending at a key whose path conditions hold for a
    lifetime live in `Γk` have an image below `target` (see the module docstring); a cyclic
    reserved borrow is only a key when its initial lifetime is live (`Value.KeyLive`).
    Proof-only. -/
structure Value.SegLive (Γk : BC.LftCtx) (source target : Value) : Prop where
  read : ∀ {ℓk : LoanId} {α : Lifetime} {P : PathElems} {w : Value}, BC.LftLive Γk α →
    HiddenPathConds Γk α source P → Read source P w → Value.SegKey Γk ℓk w w →
    Value.KeyLive Γk w →
    ∃ P' w', Read target P' w' ∧ Value.SegKey Γk ℓk w w' ∧
      ∀ (Γ : BC.LftCtx) («λ» : Lifetime), HiddenPathConds Γ «λ» source P →
        HiddenPathConds Γ «λ» target P'

namespace Value.SegLive

variable {Γk : BC.LftCtx}

theorem refl {v : Value} : Value.SegLive Γk v v :=
  ⟨fun {_} {_} {P} {w} _ _ hr hk _ => ⟨P, w, hr, hk, fun _ _ h => h⟩⟩

theorem trans {v₀ v₁ v₂ : Value} (h₀₁ : Value.SegLive Γk v₀ v₁)
    (h₁₂ : Value.SegLive Γk v₁ v₂) : Value.SegLive Γk v₀ v₂ := by
  constructor
  intro ℓk α P w hα hP hr hk hkl
  obtain ⟨P₁, w₁, hr₁, hk₁, hc₁⟩ := h₀₁.read hα hP hr hk hkl
  obtain ⟨P₂, w₂, hr₂, hk₂, hc₂⟩ := h₁₂.read hα (hc₁ Γk α hP) hr₁ hk₁.image (hkl.image hk₁)
  exact ⟨P₂, w₂, hr₂, hk₁.trans hk₂, fun Γ lam h => hc₂ Γ lam (hc₁ Γ lam h)⟩

/-- The segments of `Value.SegTargets` for every shared loan identifier. -/
theorem of_segTargets {source target : Value}
    (h : ∀ ℓk, Value.SegTargets Γk ℓk source target) : Value.SegLive Γk source target :=
  ⟨fun {ℓk} {_} {_} {_} _ _ hr hk _ => (h ℓk).read hr hk⟩

/-- **LLBCα subtyping keeps the live segments.** -/
theorem of_subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γx : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γx Α Λ v v') : Value.SegLive Γx.ctx v v' :=
  of_segTargets fun ℓk => hsub.segTargets ℓk

/-- The structural case: the root keeps its keys, and every child of `source` which a segment
    with live path conditions may enter has a child of `target` at the same projection, whose
    head condition follows from the source's. -/
theorem children {source target : Value}
    (hroot : ∀ ℓk, Value.SegKey Γk ℓk source source → Value.KeyLive Γk source →
      Value.SegKey Γk ℓk source target)
    (hchild : ∀ e c, source.childAt e = some c →
      (∃ α, BC.LftLive Γk α ∧ HiddenHeadCond Γk α source e) →
      ∃ c', target.childAt e = some c' ∧ Value.SegLive Γk c c' ∧
        ∀ (Γ : BC.LftCtx) («λ» : Lifetime),
          HiddenHeadCond Γ «λ» source e → HiddenHeadCond Γ «λ» target e) :
    Value.SegLive Γk source target := by
  constructor
  intro ℓk α P w hα hP hr hk hkl
  cases P with
  | nil =>
      have hw := Read.det hr (.base rfl rfl)
      subst hw
      exact ⟨[], target, .base rfl rfl, hroot ℓk hk hkl, fun _ _ _ => ShcPath.nil⟩
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      obtain ⟨c', hc', hseg, hhead⟩ := hchild e c hc ⟨α, hα, ShcPath.head hP⟩
      obtain ⟨Q', w', hr', hk', hcond⟩ := hseg.read hα (ShcPath.tail hc hP) hrc hk hkl
      refine ⟨e :: Q', w', Read.cons_iff.mpr ⟨c', hc', hr'⟩, hk', ?_⟩
      intro Γ lam h
      have hh := hhead Γ lam (ShcPath.head h)
      exact ShcPath.step hc' hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 (hcond Γ lam (ShcPath.tail hc h))

/-- A value which is no key and none of whose children a segment with live path conditions may
    enter (a leaf which is no key, a mutable borrow or a reserved loan of dead initial
    lifetime) can be replaced by any value. -/
theorem of_noLive {source target : Value}
    (hroot : ∀ ℓk, Value.SegKey Γk ℓk source source → Value.KeyLive Γk source → False)
    (hchild : ∀ e c, source.childAt e = some c → ∀ α, BC.LftLive Γk α →
      ¬ HiddenHeadCond Γk α source e) :
    Value.SegLive Γk source target :=
  children (fun ℓk hk hkl => (hroot ℓk hk hkl).elim)
    (fun e c hc ⟨α, hα, hh⟩ => (hchild e c hc α hα hh).elim)

/-- A live lifetime is below no dead lifetime. -/
theorem not_le_dead {α : Lifetime} {β : Option Lifetime} (hα : BC.LftLive Γk α)
    (hβ : BC.LftDead Γk β) : ¬ BC.LftLe Γk (some α) β := by
  intro hle
  cases BC.LftDead.leDead hβ hle with
  | mem hn => exact hn hα

/-- A mutable borrow of dead initial lifetime: a segment with live path conditions does not
    dereference it. -/
theorem of_deadMutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v_c target : Value} (hdead : BC.LftDead Γk (some α₀)) :
    Value.SegLive Γk (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) target := by
  refine of_noLive (fun ℓk hk _ => hk.elim) ?_
  intro e c hc β hβ hh
  cases e with
  | deref => exact not_le_dead hβ hdead (hh.2.2.1 ℓ α₀ α τ_p_0 τ_p v_c rfl rfl)
  | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- A reserved loan of dead initial lifetime: a segment with live path conditions does not enter
    it. -/
theorem of_deadResLoan {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value} {v_c target : Value}
    (hdead : BC.LftDead Γk (some α₀)) :
    Value.SegLive Γk (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) target := by
  refine of_noLive (fun ℓk hk _ => hk.elim) ?_
  intro e c hc γ hγ hh
  cases e with
  | loan =>
      exact not_le_dead hγ hdead (hh.2.2.2 res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs rfl rfl)
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- Single-child case: the only child of `source` is at `e₀`, `source` is no key, and `target`
    has a child there. -/
theorem child {source target c c' : Value} (e₀ : PathElem)
    (hroot : ∀ ℓk, ¬ Value.SegKey Γk ℓk source source)
    (hsrc : ∀ e c₁, source.childAt e = some c₁ → e = e₀ ∧ c₁ = c)
    (htgt : target.childAt e₀ = some c')
    (hhead : ∀ (Γ : BC.LftCtx) («λ» : Lifetime),
      HiddenHeadCond Γ «λ» source e₀ → HiddenHeadCond Γ «λ» target e₀)
    (h : Value.SegLive Γk c c') :
    Value.SegLive Γk source target := by
  refine children (fun ℓk hk _ => (hroot ℓk hk).elim) ?_
  intro e c₁ hc _
  obtain ⟨rfl, rfl⟩ := hsrc e c₁ hc
  exact ⟨c', htgt, h, hhead⟩

/-- A wrapper with a single child at `e₀` which is no key, around a child at `e₀` of a target
    which has no head condition there. -/
theorem wrap {source target c c' : Value} (e₀ : PathElem)
    (hroot : ∀ ℓk, ¬ Value.SegKey Γk ℓk source source)
    (hsrc : ∀ e c₁, source.childAt e = some c₁ → e = e₀ ∧ c₁ = c)
    (htgt : target.childAt e₀ = some c')
    (hhead : ∀ (Γ : BC.LftCtx) («λ» : Lifetime), HiddenHeadCond Γ «λ» target e₀)
    (h : Value.SegLive Γk c c') : Value.SegLive Γk source target :=
  child e₀ hroot hsrc htgt (fun Γ lam _ => hhead Γ lam) h

/-- No head condition at a value which is neither a cyclic mutable borrow, a cyclic reserved
    loan, a mutable borrow nor a reserved loan. -/
private theorem noHead {Γ : BC.LftCtx} {«λ» : Lifetime} {v : Value} {e : PathElem}
    (hcmb : ∀ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c, v ≠ .cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
    (hcrl : ∀ vis' ℓ' Α_c β₀ β τ_f τs v_c, v ≠ .cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c)
    (hmb : ∀ ℓ' α₀ α τ_p_0 τ_p v_c, v ≠ .mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c)
    (hrl : ∀ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs,
      v ≠ .resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs) : HiddenHeadCond Γ «λ» v e :=
  HiddenHeadCond.of_ne hcmb hcrl hmb hrl

/-- Lift through a mutable borrow (same identifier and initial lifetime). -/
theorem mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
    {τ_p_0 τ_p τ'_p : BC.Value} {v v' : Value} (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) (.mutBorrow ℓ α₀ β τ_p_0 τ'_p v') := by
  refine child .deref (fun _ hk => by cases hk) ?_ rfl (fun _ _ h => h.mutBorrow) h
  intro e c hc
  cases e with
  | deref => exact ⟨rfl, (Option.some.inj hc).symm⟩
  | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- Lift through a shared loan (same identifier, longer lifetime). -/
theorem shrLoan {vis vis' : Bool} {ℓ : LoanId} {α α' : Option Lifetime} {v v' : Value}
    (hα : BC.LftLe Γk α α') (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.shrLoan vis ℓ α v) (.shrLoan vis' ℓ α' v') := by
  refine children ?_ ?_
  · intro ℓk hk _
    obtain ⟨hℓ, hnd, -, -, -, -, -⟩ := hk
    exact ⟨hℓ, hnd, vis', α', v', rfl, hα⟩
  · intro e c hc _
    cases e with
    | loan =>
        cases hc
        exact ⟨v', rfl, h, fun _ _ _ =>
          HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩
    | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- Componentwise case with one field replaced (tuples, ADT values). -/
theorem fieldsSet {source target c c' : Value} {vs : List Value} {i : Nat}
    (hroot : ∀ ℓk, Value.SegKey Γk ℓk source source → Value.KeyLive Γk source →
      Value.SegKey Γk ℓk source target)
    (hsrc : ∀ e x, source.childAt e = some x → ∃ j, e = .field j ∧ vs[j]? = some x)
    (htgt : ∀ j, target.childAt (.field j) = (vs.set i c')[j]?)
    (hlookup : vs[i]? = some c) (h : Value.SegLive Γk c c') :
    Value.SegLive Γk source target := by
  refine children hroot ?_
  intro e x hx _
  obtain ⟨j, rfl, hj⟩ := hsrc e x hx
  refine ⟨?_, ?_⟩
  case refine_1 => exact if hji : j = i then c' else x
  · by_cases hji : j = i
    · subst hji
      rw [hlookup] at hj
      cases hj
      have hi : j < vs.length := (List.getElem?_eq_some_iff.mp hlookup).1
      refine ⟨?_, ?_, ?_⟩
      · rw [htgt j, dif_pos rfl]
        simp [hi]
      · rw [dif_pos rfl]
        exact h
      · exact fun _ _ _ => HiddenHeadCond.of_elem (by simp) (by simp) (by simp)
    · refine ⟨?_, ?_, ?_⟩
      · rw [htgt j, dif_neg hji, List.getElem?_set_ne (fun heq => hji heq.symm)]
        exact hj
      · rw [dif_neg hji]
        exact .refl
      · exact fun _ _ _ => HiddenHeadCond.of_elem (by simp) (by simp) (by simp)

theorem tupleSet {vs : List Value} {i : Nat} {c c' : Value} (hlookup : vs[i]? = some c)
    (h : Value.SegLive Γk c c') : Value.SegLive Γk (.tuple vs) (.tuple (vs.set i c')) := by
  refine fieldsSet (vs := vs) (i := i) (fun _ hk _ => by cases hk) ?_ (fun j => rfl) hlookup h
  intro e x hx
  cases e with
  | field j => exact ⟨j, rfl, hx⟩
  | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hx

theorem adtSet {T : String} {n? : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {i : Nat} {c c' : Value}
    (hlookup : vs[i]? = some c) (h : Value.SegLive Γk c c') :
    Value.SegLive Γk (.adt T n? cons αs τs vs ηs) (.adt T n? cons αs τs (vs.set i c') ηs) := by
  refine fieldsSet (vs := vs) (i := i) (fun _ _ _ => ⟨T, n?, cons, αs, τs, vs.set i c', rfl⟩) ?_
    (fun j => rfl) hlookup h
  intro e x hx
  cases e with
  | field j => exact ⟨j, rfl, hx⟩
  | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hx

theorem box {v v' : Value} (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.box v) (.box v') := by
  refine wrap .deref (fun _ hk => by cases hk) ?_ rfl
    (fun _ _ => noHead (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) h
  intro e c hc
  cases e with
  | deref => exact ⟨rfl, (Option.some.inj hc).symm⟩
  | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- The loan-wrapper case: a source whose only child is at `loan`, which is no key, and a target
    which is a fake mutable loan. -/
theorem toFakeMutLoan {source v v' : Value} {β : Option Lifetime}
    (hroot : ∀ ℓk, ¬ Value.SegKey Γk ℓk source source)
    (hsrc : ∀ e c₁, source.childAt e = some c₁ → e = .loan ∧ c₁ = v)
    (h : Value.SegLive Γk v v') : Value.SegLive Γk source (.fakeMutLoan β v') :=
  wrap .loan hroot hsrc rfl (fun _ _ => noHead (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) h

theorem fakeMutLoan {β β' : Option Lifetime} {v v' : Value} (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.fakeMutLoan β v) (.fakeMutLoan β' v') := by
  refine toFakeMutLoan (fun _ hk => by cases hk) ?_ h
  intro e c hc
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

theorem virtualToFake {α₀ α : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} {v v' : Value} (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.virtualMutLoan α₀ α v τ_f τs) (.fakeMutLoan β v') := by
  refine toFakeMutLoan (fun _ hk => by cases hk) ?_ h
  intro e c hc
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

theorem virtualMutLoan {α₀ α α₀' α' : Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value} {v v' : Value} (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.virtualMutLoan α₀ α v τ_f τs) (.virtualMutLoan α₀' α' v' τ'_f τs') := by
  refine wrap .loan (fun _ hk => by cases hk) ?_ rfl (fun _ _ => noHead (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) h
  intro e c hc
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

theorem ghost {ηs ηs' : List Lifetime} {v v' : Value} (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.ghost v ηs) (.ghost v' ηs') := by
  refine wrap .loan (fun _ hk => by cases hk) ?_ rfl (fun _ _ => noHead (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) h
  intro e c hc
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

theorem botSome {τ τ' : BC.Value} {v v' : Value} (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.bot (some v) τ) (.bot (some v') τ') := by
  refine wrap .bot (fun _ hk => by cases hk) ?_ rfl (fun _ _ => noHead (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) h
  intro e c hc
  cases e with
  | bot => exact ⟨rfl, (Option.some.inj hc).symm⟩
  | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc

theorem var {x x' : String} {v v' : Value} (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.var x v) (.var x' v') := by
  refine wrap .var (fun _ hk => by cases hk) ?_ rfl (fun _ _ => noHead (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) h
  intro e c hc
  cases e with
  | var => exact ⟨rfl, (Option.some.inj hc).symm⟩
  | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- A cyclic mutable borrow can be replaced by any value: a logical read reaches its content
    only through the jump from its cyclic mutable loan (no Read-CyclicMutableBorrow). -/
theorem of_cyclicMutBorrow {ℓ : LoanId} {Α : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v target : Value} :
    Value.SegLive Γk (.cyclicMutBorrow ℓ Α α τ_p_0 τ_p τ_c_0 τ_c v) target := by
  refine of_noLive (fun _ hk _ => by cases hk) (fun e c hc γ _ hh => ?_)
  cases e with
  | cycle => exact hh.1 ℓ Α α τ_p_0 τ_p τ_c_0 τ_c v rfl rfl
  | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc

theorem ifThenElse {s s' : SymbolId} {b b' : Bool} {τ_i_0 τ τ'_i_0 τ' : BC.Value}
    {v v' : Value} (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.ifThenElse s b v τ_i_0 τ) (.ifThenElse s' b' v' τ'_i_0 τ') := by
  refine wrap .ifThenElse (fun _ hk => by cases hk) ?_ rfl (fun _ _ => noHead (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) h
  intro e c hc
  cases e with
  | ifThenElse => exact ⟨rfl, (Option.some.inj hc).symm⟩
  | var | deref | loan | bot | cycle | field => simp [Value.childAt] at hc

theorem resLoan {res res' vis vis' : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f : BC.Value} {τs τs' : List BC.Value}
    {v v' : Value} (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs)
      (.resLoan res' ℓ α₀ α' τ'_p v' vis' β₀ β' τ_f τs') := by
  refine child .loan (fun _ hk => by cases hk) ?_ rfl (fun _ _ h => h.resLoan) h
  intro e c hc
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

theorem activatedResLoan {α α' β β' : Option Lifetime} {τ_p τ_c τ_f τ'_p τ'_c τ'_f : BC.Value}
    {ηs ηs' : List Lifetime} {v v' : Value} (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.activatedResLoan α τ_p τ_c β τ_f v ηs)
      (.activatedResLoan α' τ'_p τ'_c β' τ'_f v' ηs') := by
  refine wrap .loan (fun _ hk => by cases hk) ?_ rfl (fun _ _ => noHead (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) h
  intro e c hc
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

theorem activatedResBorrow {α α' β β' : Option Lifetime} {τ_p τ_f τ'_p τ'_f : BC.Value}
    {v v' : Value} (h : Value.SegLive Γk v v') :
    Value.SegLive Γk (.activatedResBorrow α τ_p β τ_f v) (.activatedResBorrow α' τ'_p β' τ'_f v') := by
  refine wrap .loan (fun _ hk => by cases hk) ?_ rfl (fun _ _ => noHead (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) h
  intro e c hc
  cases e with
  | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- A leaf which is no key (a mutable loan, a shared borrow, …) can be replaced by any value. -/
theorem of_leaf {source target : Value} (hroot : ∀ ℓk, ¬ Value.SegKey Γk ℓk source source)
    (hleaf : ∀ e, source.childAt e = none) : Value.SegLive Γk source target :=
  of_noLive (fun ℓk hk _ => hroot ℓk hk) (fun e c hc => by rw [hleaf e] at hc; cases hc)

theorem of_mutLoan {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} {target : Value} :
    Value.SegLive Γk (.mutLoan vis ℓ α₀ α τ_f τs) target :=
  of_leaf (fun _ hk => by cases hk) (fun e => by
    cases e with
    | var | deref | loan | bot | cycle | field | ifThenElse => rfl)

theorem of_shrBorrow {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ_b : BC.Value} {α : Option Lifetime}
    {target : Value} : Value.SegLive Γk (.shrBorrow ℓ α₀ τ₀ α τ_b) target :=
  of_leaf (fun _ hk => by cases hk) (fun e => by
    cases e with
    | var | deref | loan | bot | cycle | field | ifThenElse => rfl)

/-- Componentwise case (tuples, ADT values), every field related. -/
theorem fields {source target : Value} {vs vs' : List Value}
    (hroot : ∀ ℓk, Value.SegKey Γk ℓk source source → Value.KeyLive Γk source →
      Value.SegKey Γk ℓk source target)
    (hsrc : ∀ e x, source.childAt e = some x → ∃ j, e = .field j ∧ vs[j]? = some x)
    (htgt : ∀ j, target.childAt (.field j) = vs'[j]?)
    (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.SegLive Γk vs[i] vs'[i]) :
    Value.SegLive Γk source target := by
  refine children hroot ?_
  intro e x hx _
  obtain ⟨j, rfl, hj⟩ := hsrc e x hx
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  refine ⟨vs'[j]'(hlen ▸ hlt), ?_, h j hlt, fun _ _ _ => HiddenHeadCond.of_elem (by simp) (by simp) (by simp)⟩
  rw [htgt j]
  exact List.getElem?_eq_getElem _

theorem tuples {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.SegLive Γk vs[i] vs'[i]) :
    Value.SegLive Γk (.tuple vs) (.tuple vs') := by
  refine fields (vs := vs) (fun _ hk _ => by cases hk) ?_ (fun j => rfl) hlen h
  intro e x hx
  cases e with
  | field j => exact ⟨j, rfl, hx⟩
  | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hx

theorem adts {T : String} {n? : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs vs' : List Value} {ηs : List Lifetime}
    (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.SegLive Γk vs[i] vs'[i]) :
    Value.SegLive Γk (.adt T n? cons αs τs vs ηs) (.adt T n? cons αs τs vs' ηs) := by
  refine fields (vs := vs) (fun _ _ _ => ⟨T, n?, cons, αs, τs, vs', rfl⟩) ?_ (fun j => rfl) hlen h
  intro e x hx
  cases e with
  | field j => exact ⟨j, rfl, hx⟩
  | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hx

/-- A cyclic reserved borrow of dead initial lifetime (a leaf, no key for a live read) can be
    replaced by any value. -/
theorem of_deadCyclicResBorrow {ℓ : LoanId} {Α : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} {target : Value}
    (hdead : BC.LftDead Γk (some β₀)) :
    Value.SegLive Γk (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) target := by
  refine of_noLive (fun _ _ hkl => ?_) (fun e c hc => ?_)
  · cases hdead with
    | mem hn => exact hn (hkl _ _ _ _ _ _ _ _ rfl)
  · cases e with
    | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- A cyclic reserved loan can be replaced by any value: a logical read reaches its content only
    through the jump from its cyclic reserved borrow, not positionally (reference: the segments
    of `hidden_constraints_valid` use neither Read-CyclicMutableBorrow nor
    Read-CyclicReservedLoan). -/
theorem of_cyclicResLoan {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {v target : Value} :
    Value.SegLive Γk (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v) target := by
  refine of_noLive (fun _ hk _ => by cases hk) (fun e c hc α _ hh => ?_)
  cases e with
  | loan => exact hh.2.1 vis ℓ Α β₀ β τ_f τs v rfl rfl
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

theorem of_resBorrow {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value} {target : Value} :
    Value.SegLive Γk (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) target :=
  of_leaf (fun _ hk => by cases hk) (fun e => by
    cases e with
    | var | deref | loan | bot | cycle | field | ifThenElse => rfl)

end Value.SegLive

end BorrowCheck.LLBCA

end

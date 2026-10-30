/-
  BorrowCheck.LLBCA.Proofs.Typing.SubtypeHiddenSeg — LLBCα subtyping keeps the segments of
  the logical reads of `hidden_constraints_valid(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Lifetime
  contexts).

  No subtyping rule discards a value: Subtype-Bot keeps `⊥(v')` readable through `bot`, the
  Dead-Left rules drop only a wrapper, the Right rules add one, and Subtype-Adt keeps the hidden
  list. The path conditions only concern mutable borrows (entered by `deref`) and reserved
  loans (entered by `loan`), whose initial lifetimes Subtype-MutableBorrow and
  Subtype-ReservedLoan keep, and which no rule creates from anything else.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedHiddenConstraints
public import BorrowCheck.LLBCA.Subtyping

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Lean-only: the values ending a segment of a logical read of `hidden_constraints_valid`
    (ADT values, cyclic mutable loans, cyclic reserved borrows), related to their images
    under subtyping, which keep the hidden list, the loan identifier, and the loan identifier
    and initial lifetime respectively. -/
def Value.HiddenKey : Value → Value → Prop
  | .adt _ _ _ _ _ _ ηs, w => ∃ T n cons αs? τs vs, w = .adt T n cons αs? τs vs ηs
  | .cyclicMutLoan _ ℓ _ _ _ _, w => ∃ vis Α α τ_f τs, w = .cyclicMutLoan vis ℓ Α α τ_f τs
  | .cyclicResBorrow ℓ _ β₀ _ _ _ _ _, w =>
      ∃ Α β τ_f_0 τ_f τ_p τs, w = .cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs
  | _, _ => False

theorem Value.HiddenKey.trans {a b c : Value} (hab : Value.HiddenKey a b)
    (hbc : Value.HiddenKey b c) : Value.HiddenKey a c := by
  cases a with
  | adt T n cons αs? τs vs ηs =>
      obtain ⟨T', n', cons', αs'?, τs', vs', rfl⟩ := hab
      exact hbc
  | cyclicMutLoan vis ℓ Α α τ_f τs =>
      obtain ⟨vis', Α', α', τ_f', τs', rfl⟩ := hab
      exact hbc
  | cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs =>
      obtain ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩ := hab
      exact hbc
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
  | cyclicMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan | box | bot
  | fnPtr | ifThenElse =>
      exact hab.elim

/-- Lean-only: `Value.HiddenKey`, extended by the shared loan of identifier `ℓk` whose lifetime is
    not dead in `Γk`, related to its images under subtyping, which keep the identifier and only
    grow the lifetime (Subtype-SharedLoan; Subtype-SharedLoan-Dead-Left drops only loans of a
    dead lifetime). Used to transport a logical read ending at a given shared loan. -/
def Value.SegKey (Γk : BC.LftCtx) (ℓk : LoanId) : Value → Value → Prop
  | .shrLoan _ ℓ α _, w => ℓ = ℓk ∧ ¬ BC.LftDead Γk α ∧
      ∃ vis' α' c', w = .shrLoan vis' ℓ α' c' ∧ BC.LftLe Γk α α'
  | v, w => Value.HiddenKey v w

theorem Value.SegKey.trans {Γk : BC.LftCtx} {ℓk : LoanId} {a b c : Value}
    (hab : Value.SegKey Γk ℓk a b) (hbc : Value.SegKey Γk ℓk b c) : Value.SegKey Γk ℓk a c := by
  cases a with
  | adt T n cons αs? τs vs ηs =>
      obtain ⟨T', n', cons', αs'?, τs', vs', rfl⟩ := hab
      exact hbc
  | cyclicMutLoan vis ℓ Α α τ_f τs =>
      obtain ⟨vis', Α', α', τ_f', τs', rfl⟩ := hab
      exact hbc
  | cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs =>
      obtain ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩ := hab
      exact hbc
  | shrLoan vis ℓ α v =>
      obtain ⟨hℓ, hnd, vis', α', c', rfl, hle⟩ := hab
      obtain ⟨-, -, vis'', α'', c'', rfl, hle'⟩ := hbc
      exact ⟨hℓ, hnd, vis'', α'', c'', rfl, hle.trans hle'⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
  | cyclicMutBorrow | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan | box | bot
  | fnPtr | ifThenElse =>
      exact hab.elim

/-- The image of a key is a key. -/
theorem Value.SegKey.image {Γk : BC.LftCtx} {ℓk : LoanId} {a b : Value}
    (hab : Value.SegKey Γk ℓk a b) : Value.SegKey Γk ℓk b b := by
  cases a with
  | adt T n cons αs? τs vs ηs =>
      obtain ⟨T', n', cons', αs'?, τs', vs', rfl⟩ := hab
      exact ⟨T', n', cons', αs'?, τs', vs', rfl⟩
  | cyclicMutLoan vis ℓ Α α τ_f τs =>
      obtain ⟨vis', Α', α', τ_f', τs', rfl⟩ := hab
      exact ⟨vis', Α', α', τ_f', τs', rfl⟩
  | cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs =>
      obtain ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩ := hab
      exact ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩
  | shrLoan vis ℓ α v =>
      obtain ⟨hℓ, hnd, vis', α', c', rfl, hle⟩ := hab
      exact ⟨hℓ, fun hd => hnd (hd.leDead hle), vis', α', c', rfl, BC.LftLe.refl rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
  | cyclicMutBorrow | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan | box | bot
  | fnPtr | ifThenElse =>
      exact hab.elim

/-- A hidden key is a key. -/
theorem Value.SegKey.of_hiddenKey {Γk : BC.LftCtx} {ℓk : LoanId} {a b : Value}
    (h : Value.HiddenKey a b) : Value.SegKey Γk ℓk a b := by
  cases a with
  | adt | cyclicMutLoan | cyclicResBorrow => exact h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
  | cyclicMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan | box | bot
  | fnPtr | ifThenElse =>
      exact h.elim

/-- The image of a hidden key is related by `Value.HiddenKey`. -/
theorem Value.SegKey.toHiddenKey {Γk : BC.LftCtx} {ℓk : LoanId} {a b : Value}
    (hk : Value.HiddenKey a a) (h : Value.SegKey Γk ℓk a b) : Value.HiddenKey a b := by
  cases a with
  | adt | cyclicMutLoan | cyclicResBorrow => exact h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
  | cyclicMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan | box | bot
  | fnPtr | ifThenElse =>
      exact hk.elim

/-- The path conditions at the head of a read path: `v` is not a cyclic mutable borrow entered
    by `cycle` nor a cyclic reserved loan entered by `loan`, and `λ` is below the initial
    lifetime of `v` when `v` is a mutable borrow entered by `deref` or a reserved loan entered
    by `loan`. -/
def HiddenHeadCond (Γ : BC.LftCtx) («λ» : Lifetime) (v : Value) (e : PathElem) : Prop :=
  (∀ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c, e = .cycle →
    v ≠ .cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
  (∀ vis' ℓ' Α_c β₀ β τ_f τs v_c, e = .loan →
    v ≠ .cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c) ∧
  (∀ ℓ' α₀ α τ_p_0 τ_p v_c, e = .deref → v = .mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c →
    BC.LftLe Γ (some «λ») (some α₀)) ∧
  (∀ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, e = .loan →
    v = .resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs → BC.LftLe Γ (some «λ») (some α₀))

theorem ShcPath.head {Γ : BC.LftCtx} {«λ» : Lifetime} {v : Value} {e : PathElem}
    {P : PathElems} (h : ShcPath Γ «λ» v (e :: P)) : HiddenHeadCond Γ «λ» v e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c he hv
    subst he hv
    exact h.1 [] P ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c rfl (Read.base rfl rfl)
  · intro vis' ℓ' Α_c β₀ β τ_f τs v_c he hv
    subst he hv
    exact h.2.1 [] P vis' ℓ' Α_c β₀ β τ_f τs v_c rfl (Read.base rfl rfl)
  · intro ℓ' α₀ α τ_p_0 τ_p v_c he hv
    subst he hv
    exact h.2.2.1 [] P ℓ' α₀ α τ_p_0 τ_p v_c rfl (.base rfl rfl)
  · intro res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs he hv
    subst he hv
    exact h.2.2.2 [] P res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs rfl (.base rfl rfl)

/-- A value which is neither a cyclic mutable borrow, a cyclic reserved loan, a mutable borrow
    nor a reserved loan has no head condition. -/
theorem HiddenHeadCond.of_ne {Γ : BC.LftCtx} {«λ» : Lifetime} {v : Value} {e : PathElem}
    (hcmb : ∀ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c, v ≠ .cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
    (hcrl : ∀ vis' ℓ' Α_c β₀ β τ_f τs v_c, v ≠ .cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c)
    (hmb : ∀ ℓ' α₀ α τ_p_0 τ_p v_c, v ≠ .mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c)
    (hrl : ∀ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs,
      v ≠ .resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs) :
    HiddenHeadCond Γ «λ» v e :=
  ⟨fun ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c _ => hcmb ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c,
    fun vis' ℓ' Α_c β₀ β τ_f τs v_c _ => hcrl vis' ℓ' Α_c β₀ β τ_f τs v_c,
    fun ℓ' α₀ α τ_p_0 τ_p v_c _ hv => (hmb ℓ' α₀ α τ_p_0 τ_p v_c hv).elim,
    fun res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs _ hv =>
      (hrl res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hv).elim⟩

/-- Lean-only: every segment of a logical read of `hidden_constraints_valid` below `source`
    ending at an ADT value, a cyclic mutable loan or a cyclic reserved borrow has an image below
    `target`, ending at the corresponding value (`Value.HiddenKey`) and satisfying the path
    conditions whenever the source segment does. -/
structure Value.HiddenSegTargets (source target : Value) : Prop where
  read : ∀ {P : PathElems} {w : Value}, Read source P w → Value.HiddenKey w w →
    ∃ P' w', Read target P' w' ∧ Value.HiddenKey w w' ∧
      ∀ (Γ : BC.LftCtx) («λ» : Lifetime), ShcPath Γ «λ» source P → ShcPath Γ «λ» target P'

namespace Value.HiddenSegTargets

theorem refl {v : Value} : Value.HiddenSegTargets v v :=
  ⟨fun {P} {w} hr hk => ⟨P, w, hr, hk, fun _ _ h => h⟩⟩

theorem trans {v₀ v₁ v₂ : Value} (h₀₁ : Value.HiddenSegTargets v₀ v₁)
    (h₁₂ : Value.HiddenSegTargets v₁ v₂) : Value.HiddenSegTargets v₀ v₂ := by
  constructor
  intro P w hr hk
  obtain ⟨P₁, w₁, hr₁, hk₁, hc₁⟩ := h₀₁.read hr hk
  have hk₁₁ : Value.HiddenKey w₁ w₁ := by
    cases w with
    | adt T n cons αs? τs vs ηs =>
        obtain ⟨T', n', cons', αs'?, τs', vs', rfl⟩ := hk₁
        exact ⟨T', n', cons', αs'?, τs', vs', rfl⟩
    | cyclicMutLoan vis ℓ Α α τ_f τs =>
        obtain ⟨vis', Α', α', τ_f', τs', rfl⟩ := hk₁
        exact ⟨vis', Α', α', τ_f', τs', rfl⟩
    | cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs =>
        obtain ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩ := hk₁
        exact ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
    | cyclicMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
    | activatedResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan | box | bot
    | fnPtr | ifThenElse =>
        exact hk.elim
  obtain ⟨P₂, w₂, hr₂, hk₂, hc₂⟩ := h₁₂.read hr₁ hk₁₁
  exact ⟨P₂, w₂, hr₂, hk₁.trans hk₂, fun Γ lam h => hc₂ Γ lam (hc₁ Γ lam h)⟩

end Value.HiddenSegTargets

/-- Lean-only: `Value.SegTargets Γk ℓk` for the keys `Value.SegKey Γk ℓk` (the hidden keys and
    the shared loan `ℓk` while its lifetime is not dead in `Γk`). -/
structure Value.SegTargets (Γk : BC.LftCtx) (ℓk : LoanId) (source target : Value) : Prop where
  read : ∀ {P : PathElems} {w : Value}, Read source P w → Value.SegKey Γk ℓk w w →
    ∃ P' w', Read target P' w' ∧ Value.SegKey Γk ℓk w w' ∧
      ∀ (Γ : BC.LftCtx) («λ» : Lifetime), ShcPath Γ «λ» source P → ShcPath Γ «λ» target P'

namespace Value.SegTargets

theorem refl {Γk : BC.LftCtx} {ℓk : LoanId} {v : Value} : Value.SegTargets Γk ℓk v v :=
  ⟨fun {P} {w} hr hk => ⟨P, w, hr, hk, fun _ _ h => h⟩⟩

theorem trans {Γk : BC.LftCtx} {ℓk : LoanId} {v₀ v₁ v₂ : Value}
    (h₀₁ : Value.SegTargets Γk ℓk v₀ v₁)
    (h₁₂ : Value.SegTargets Γk ℓk v₁ v₂) : Value.SegTargets Γk ℓk v₀ v₂ := by
  constructor
  intro P w hr hk
  obtain ⟨P₁, w₁, hr₁, hk₁, hc₁⟩ := h₀₁.read hr hk
  have hk₁₁ := hk₁.image
  obtain ⟨P₂, w₂, hr₂, hk₂, hc₂⟩ := h₁₂.read hr₁ hk₁₁
  exact ⟨P₂, w₂, hr₂, hk₁.trans hk₂, fun Γ lam h => hc₂ Γ lam (hc₁ Γ lam h)⟩

/-- The structural case: the root keeps its key, and every child of `source` has a child of
    `target` at the same projection, whose head condition follows from the source's. -/
theorem children {Γk : BC.LftCtx} {ℓk : LoanId} {source target : Value}
    (hroot : Value.SegKey Γk ℓk source source → Value.SegKey Γk ℓk source target)
    (hchild : ∀ e c, source.childAt e = some c →
      ∃ c', target.childAt e = some c' ∧ Value.SegTargets Γk ℓk c c' ∧
        ∀ (Γ : BC.LftCtx) («λ» : Lifetime),
          HiddenHeadCond Γ «λ» source e → HiddenHeadCond Γ «λ» target e) :
    Value.SegTargets Γk ℓk source target := by
  constructor
  intro P w hr hk
  cases P with
  | nil =>
      have hw := Read.det hr (.base rfl rfl)
      subst hw
      exact ⟨[], target, .base rfl rfl, hroot hk, fun _ _ _ => ShcPath.nil⟩
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      obtain ⟨c', hc', hseg, hhead⟩ := hchild e c hc
      obtain ⟨Q', w', hr', hk', hcond⟩ := hseg.read hrc hk
      refine ⟨e :: Q', w', Read.cons_iff.mpr ⟨c', hc', hr'⟩, hk', ?_⟩
      intro Γ lam h
      have hh := hhead Γ lam h.head
      exact ShcPath.step hc' hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 (hcond Γ lam (h.tail hc))

/-- A wrapper of `source` removed by subtyping (the Dead-Left rules): its only child is entered
    by `loan`, and it is neither a reserved loan nor a key. -/
theorem dropLeft {Γk : BC.LftCtx} {ℓk : LoanId} {source child target : Value}
    (hk : ¬ Value.SegKey Γk ℓk source source)
    (hc : source.childAt .loan = some child)
    (honly : ∀ e c, source.childAt e = some c → e = .loan)
    (h : Value.SegTargets Γk ℓk child target) :
    Value.SegTargets Γk ℓk source target := by
  constructor
  intro P w hr hkw
  cases P with
  | nil =>
      have hw := Read.det hr (.base rfl rfl)
      subst hw
      exact (hk hkw).elim
  | cons e Q =>
      obtain ⟨c, hc', hrc⟩ := Read.cons_iff.mp hr
      have he := honly e c hc'
      subst he
      rw [hc] at hc'
      cases hc'
      obtain ⟨Q', w', hr', hk', hcond⟩ := h.read hrc hkw
      exact ⟨Q', w', hr', hk', fun Γ lam hP => hcond Γ lam (hP.tail hc)⟩

/-- A wrapper added around the target by subtyping (Subtype-Bot, the Right rules), with no
    head condition. -/
theorem addRight {Γk : BC.LftCtx} {ℓk : LoanId} {source child target : Value}
    {e : PathElem}
    (hc : target.childAt e = some child)
    (hhead : ∀ (Γ : BC.LftCtx) («λ» : Lifetime), HiddenHeadCond Γ «λ» target e)
    (h : Value.SegTargets Γk ℓk source child) :
    Value.SegTargets Γk ℓk source target := by
  constructor
  intro P w hr hkw
  obtain ⟨P', w', hr', hk', hcond⟩ := h.read hr hkw
  exact ⟨e :: P', w', Read.cons_iff.mpr ⟨child, hc, hr'⟩, hk',
    fun Γ lam hP => ShcPath.step hc (hhead Γ lam).1 (hhead Γ lam).2.1 (hhead Γ lam).2.2.1
      (hhead Γ lam).2.2.2 (hcond Γ lam hP)⟩

end Value.SegTargets


theorem HiddenHeadCond.of_elem {Γ : BC.LftCtx} {«λ» : Lifetime} {v : Value} {e : PathElem}
    (hcy : e ≠ .cycle) (hd : e ≠ .deref) (hl : e ≠ .loan) : HiddenHeadCond Γ «λ» v e :=
  ⟨fun _ _ _ _ _ _ _ _ he _ => (hcy he).elim, fun _ _ _ _ _ _ _ _ he _ => (hl he).elim,
    fun _ _ _ _ _ _ he _ => (hd he).elim, fun _ _ _ _ _ _ _ _ _ _ _ he _ => (hl he).elim⟩

/-- Componentwise case (tuples, ADT values): the children are the fields. -/
theorem Value.SegTargets.fields {Γk : BC.LftCtx} {ℓk : LoanId} {source target : Value}
    {vs vs' : List Value}
    (hroot : Value.SegKey Γk ℓk source source → Value.SegKey Γk ℓk source target)
    (hsrc : ∀ e c, source.childAt e = some c → ∃ i, e = .field i ∧ vs[i]? = some c)
    (htgt : ∀ i, target.childAt (.field i) = vs'[i]?)
    (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.SegTargets Γk ℓk vs[i] vs'[i]) :
    Value.SegTargets Γk ℓk source target := by
  refine Value.SegTargets.children hroot ?_
  intro e c hc
  obtain ⟨i, rfl, hi⟩ := hsrc e c hc
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  refine ⟨vs'[i]'(hlen ▸ hlt), ?_, h i hlt, fun _ _ _ => HiddenHeadCond.of_elem (by simp) (by simp) (by simp)⟩
  rw [htgt i]
  exact List.getElem?_eq_getElem _

/-- Single-child case: the only child of `source` is at `e₀`, and `target` has a child there. -/
theorem Value.SegTargets.child {Γk : BC.LftCtx} {ℓk : LoanId} {source target c c' : Value}
    (e₀ : PathElem)
    (hroot : ¬ Value.SegKey Γk ℓk source source)
    (hsrc : ∀ e c₁, source.childAt e = some c₁ → e = e₀ ∧ c₁ = c)
    (htgt : target.childAt e₀ = some c')
    (hhead : ∀ (Γ : BC.LftCtx) («λ» : Lifetime),
      HiddenHeadCond Γ «λ» source e₀ → HiddenHeadCond Γ «λ» target e₀)
    (h : Value.SegTargets Γk ℓk c c') :
    Value.SegTargets Γk ℓk source target := by
  refine Value.SegTargets.children (fun hk => (hroot hk).elim) ?_
  intro e c₁ hc
  obtain ⟨rfl, rfl⟩ := hsrc e c₁ hc
  exact ⟨c', htgt, h, hhead⟩

/-- Leaf case: `source` has no child. -/
theorem Value.SegTargets.leaf {Γk : BC.LftCtx} {ℓk : LoanId} {source target : Value}
    (hroot : Value.SegKey Γk ℓk source source → Value.SegKey Γk ℓk source target)
    (hsrc : ∀ e c, source.childAt e = some c → False) :
    Value.SegTargets Γk ℓk source target :=
  Value.SegTargets.children hroot fun e c hc => (hsrc e c hc).elim

theorem HiddenHeadCond.mutBorrow {Γ : BC.LftCtx} {«λ» : Lifetime} {ℓ : LoanId} {α₀ : Lifetime}
    {α β : Option Lifetime} {τ_p_0 τ_p τ'_p : BC.Value} {v_c v'_c : Value} {e : PathElem}
    (h : HiddenHeadCond Γ «λ» (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) e) :
    HiddenHeadCond Γ «λ» (.mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c) e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ hv
    cases hv
  · intro _ _ _ _ _ _ _ _ _ hv
    cases hv
  · intro ℓ' α₀' α' σ_p_0 σ_p w he hv
    simp only [Value.mutBorrow.injEq] at hv
    obtain ⟨rfl, rfl, -, -, -, -⟩ := hv
    exact h.2.2.1 ℓ α₀ α τ_p_0 τ_p v_c he rfl
  · intro res ℓ' α₀' α' σ_p w vis' β₀ β' τ_f τs _ hv
    cases hv

theorem HiddenHeadCond.resLoan {Γ : BC.LftCtx} {«λ» : Lifetime} {res res' vis vis' : Bool}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f : BC.Value}
    {v_c v'_c : Value} {τs τs' : List BC.Value} {e : PathElem}
    (h : HiddenHeadCond Γ «λ» (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) e) :
    HiddenHeadCond Γ «λ» (.resLoan res' ℓ α₀ α' τ'_p v'_c vis' β₀ β' τ_f τs') e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ hv
    cases hv
  · intro _ _ _ _ _ _ _ _ _ hv
    cases hv
  · intro ℓ' α₀' α'' σ_p_0 σ_p w _ hv
    cases hv
  · intro r ℓ' α₀' a σ_p w v' b₀ b f ts he hv
    simp only [Value.resLoan.injEq] at hv
    obtain ⟨-, rfl, rfl, -⟩ := hv
    exact h.2.2.2 res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs he rfl

/-- **LLBCα subtyping keeps the segments of the logical reads** ending at a key
    (`Value.SegKey`: those of `hidden_constraints_valid`, and the shared loan `ℓk` while its
    lifetime is not dead in the context of the subtyping). -/
theorem Subtype.segTargets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γx : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} (ℓk : LoanId)
    (hsub : Subtype D Δ Γx Α Λ v v') : Value.SegTargets Γx.ctx ℓk v v' := by
  induction hsub with
  | refl heq =>
      subst heq
      exact Value.SegTargets.refl
  | transRule _ _ ih₀₁ ih₁₂ => exact ih₀₁.trans ih₁₂
  | literalValue =>
      subst_vars
      refine Value.SegTargets.leaf (fun h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow =>
      subst_vars
      refine Value.SegTargets.child .deref (fun h => by cases h) ?_ rfl (fun _ _ h => h.mutBorrow) ‹_›
      intro e c hc
      cases e with
      | deref => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadMutBorrow =>
      subst_vars
      refine Value.SegTargets.leaf (fun h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow =>
      subst_vars
      refine Value.SegTargets.child .cycle (fun h => by cases h) ?_ rfl
        (fun _ _ h => (h.1 _ _ _ _ _ _ _ _ rfl rfl).elim) ‹_›
      intro e c hc
      cases e with
      | cycle => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | shrBorrow =>
      subst_vars
      refine Value.SegTargets.leaf (fun h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadShrBorrow =>
      subst_vars
      refine Value.SegTargets.leaf (fun h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | mutLoan =>
      subst_vars
      refine Value.SegTargets.leaf (fun h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutLoan =>
      subst_vars
      refine Value.SegTargets.leaf (fun _ => by exact ⟨_, _, _, _, _, rfl⟩) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan =>
      subst_vars
      refine Value.SegTargets.child .loan (fun h => by cases h) ?_ rfl (fun _ _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan =>
      subst_vars
      refine Value.SegTargets.child .loan (fun h => by cases h) ?_ rfl (fun _ _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoanDeadLeft =>
      rename_i v v' v_inner α₀ α τ_f τ_s vl hv _ hlen h0 hn _ _ ih
      subst hv
      have hchain : ∀ k (hk : k < vl.length), Value.SegTargets Γx.ctx ℓk vl[0] vl[k] := by
        intro k
        induction k with
        | zero => exact fun _ => Value.SegTargets.refl
        | succ k ihk =>
            intro hk
            exact Value.SegTargets.trans (ihk (by omega)) (ih k (by omega))
      have hall : Value.SegTargets Γx.ctx ℓk vl[0] vl[(τ_f :: τ_s).length] :=
        hchain _ (by omega)
      rw [h0, hn] at hall
      refine Value.SegTargets.dropLeft (fun h => by cases h) rfl ?_ hall
      intro e c hc
      cases e with
      | loan => rfl
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoanDeadLeft =>
      subst_vars
      refine Value.SegTargets.dropLeft (fun h => by cases h) rfl ?_ ‹_›
      intro e c hc
      cases e with
      | loan => rfl
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | shrLoan hv hv' hle _ _ _ ih =>
      subst hv hv'
      refine Value.SegTargets.children (fun h => ⟨h.1, h.2.1, _, _, _, rfl, hle⟩) ?_
      intro e c hc
      cases e with
      | loan =>
          cases hc
          exact ⟨_, rfl, ih, fun _ _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | resBorrow =>
      subst_vars
      refine Value.SegTargets.leaf (fun h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResBorrow =>
      subst_vars
      refine Value.SegTargets.leaf (fun _ => by exact ⟨_, _, _, _, _, _, rfl⟩) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrow =>
      subst_vars
      refine Value.SegTargets.child .loan (fun h => by cases h) ?_ rfl (fun _ _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrowLeft =>
      subst_vars
      refine Value.SegTargets.dropLeft (fun h => by cases h) rfl ?_ ‹_›
      intro e c hc
      cases e with
      | loan => rfl
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrowRight =>
      subst_vars
      exact Value.SegTargets.addRight (e := .loan) rfl
        (fun _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) Value.SegTargets.refl
  | resLoan =>
      subst_vars
      refine Value.SegTargets.child .loan (fun h => by cases h) ?_ rfl (fun _ _ h => h.resLoan) ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan =>
      subst_vars
      refine Value.SegTargets.child .loan (fun h => by cases h) ?_ rfl
        (fun _ _ h => (h.2.1 _ _ _ _ _ _ _ _ rfl rfl).elim) ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoan =>
      subst_vars
      refine Value.SegTargets.child .loan (fun h => by cases h) ?_ rfl (fun _ _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoanLeft =>
      subst_vars
      refine Value.SegTargets.child .loan (fun h => by cases h) ?_ rfl (fun _ _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoanRight =>
      subst_vars
      exact Value.SegTargets.addRight (e := .loan) rfl
        (fun _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) Value.SegTargets.refl
  | ghost =>
      subst_vars
      refine Value.SegTargets.child .loan (fun h => by cases h) ?_ rfl (fun _ _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | box =>
      subst_vars
      refine Value.SegTargets.child .deref (fun h => by cases h) ?_ rfl (fun _ _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
      intro e c hc
      cases e with
      | deref => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | fnPtr =>
      subst_vars
      refine Value.SegTargets.leaf (fun h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | bot =>
      subst_vars
      exact Value.SegTargets.addRight (e := .bot) rfl
        (fun _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
  | botBotEmpty =>
      subst_vars
      refine Value.SegTargets.leaf (fun h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | botBotValue =>
      subst_vars
      refine Value.SegTargets.child .bot (fun h => by cases h) ?_ rfl (fun _ _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
      intro e c hc
      cases e with
      | bot => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | shrLoanDeadLeft hv hdead _ ih =>
      subst hv
      refine Value.SegTargets.dropLeft (fun h => h.2.1 hdead) rfl ?_ ih
      intro e c hc
      cases e with
      | loan => rfl
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoanRight =>
      subst_vars
      exact Value.SegTargets.addRight (e := .loan) rfl
        (fun _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
  | fakeMutLoanRight =>
      subst_vars
      exact Value.SegTargets.addRight (e := .loan) rfl
        (fun _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
  | shrLoanRight =>
      subst_vars
      exact Value.SegTargets.addRight (e := .loan) rfl
        (fun _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
  | tuple =>
      rename_i vs vs' hs ht hlen _ ih
      subst hs ht
      refine Value.SegTargets.fields (vs := vs) (vs' := vs') (fun h => by cases h) ?_
        (fun _ => rfl) hlen ih
      intro e c hc
      cases e with
      | field i => exact ⟨i, rfl, hc⟩
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | adt =>
      rename_i T n cons cons' αs? αs'? τs τs' vs vs' ηs hs ht _ _ _ _ _ hlen _ _ ih
      subst hs ht
      refine Value.SegTargets.fields (vs := vs) (vs' := vs')
        (fun _ => ⟨T, n, cons', αs'?, τs', vs', rfl⟩) ?_ (fun _ => rfl) hlen ih
      intro e c hc
      cases e with
      | field i => exact ⟨i, rfl, hc⟩
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | symbolicElim =>
      subst_vars
      refine Value.SegTargets.leaf (fun h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | symbolicSubtype =>
      subst_vars
      refine Value.SegTargets.leaf (fun h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse =>
      subst_vars
      refine Value.SegTargets.child .ifThenElse (fun h => by cases h) ?_ rfl (fun _ _ _ => HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)) ‹_›
      intro e c hc
      cases e with
      | ifThenElse => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | loan | bot | cycle | field => simp [Value.childAt] at hc


/-- The segments ending at a hidden key. -/
theorem Value.SegTargets.toHidden {Γk : BC.LftCtx} {ℓk : LoanId} {source target : Value}
    (h : Value.SegTargets Γk ℓk source target) : Value.HiddenSegTargets source target := by
  constructor
  intro P w hr hk
  obtain ⟨P', w', hr', hk', hc⟩ := h.read hr (Value.SegKey.of_hiddenKey hk)
  exact ⟨P', w', hr', hk'.toHiddenKey hk, hc⟩

/-- **LLBCα subtyping keeps the segments of the logical reads** of
    `hidden_constraints_valid` (in any extended lifetime context). -/
theorem Subtype.hiddenSegTargets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γx : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γx Α Λ v v') : Value.HiddenSegTargets v v' :=
  (hsub.segTargets ⟨0⟩).toHidden
end BorrowCheck.LLBCA

end

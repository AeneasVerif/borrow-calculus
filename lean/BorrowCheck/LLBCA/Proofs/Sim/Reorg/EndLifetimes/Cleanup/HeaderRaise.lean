module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterRevealedSteps

/-!
# A header raise only matters at the raised fold's field anchors (round 44)

Design F6″ (`reports/bc3-design-f6b.md` §8.2, §9; WP-10/WP-11 preparation): a chain step of the
post-phase walk raises the stored type arguments of folded values on the written path. A raise
of the fold `x` at `Z` into `x'` (`Value.HdrStep`: same constructor, children, hidden lifetimes
and anchor, other `τs`) is a write `Write root Z x' root'` whose old node is `x`. Every reading
of P3D sees through it except the typing anchors at a field of the raised fold itself
(`Value.TypeAnchor`'s field case reads the fold's own header):

* the structural walk (`Value.StructAtD.write_equiv`, `Value.StructAtD.hdrStep`): a walk passing
  through the raised fold uses the walking type's arguments (the `adt` step), not the stored
  ones; across any write whose new node walks as the old one;
* reads (`Write.hdr_read`), folded spines (`Value.FoldedSpineAlong.hdr`), loans
  (`Value.HardLoanAt.hdr_back`), activated contents and hiding folds;
* typing anchors (`Value.TypeAnchor.hdr`), deep ⊥ (`Value.BelowBotD.hdr`), crossability
  (`Value.CrossableD.hdr_back`) and landing (`Value.LandedAt.hdr`): kept, up to a witness at
  `Z ++ [field k]` (`Value.HdrFieldAnchor`);
* P3D (`Env.P3D.update_hdr`), given that these escapes are vacuous (`Env.HdrEscFree`), and along
  a chain of header writes (`Value.HdrChain`, `Value.HdrChain.lift`,
  `Env.P3D.update_hdrChain`). A raise of the walk is its leaf's write followed by such a chain
  (`Value.RaiseWrap.hdrChain`, `Cleanup/PostWalkP3D.lean`).

The statements depend on `Value.StructAtD` only through `Value.StructAtD.write_equiv` and
`Value.StructAtD.hdrStep`, whose proofs case on its constructors; every constructor reads the
value only through its constructor, its children, `FoldedSpineAlong [.loan]` and its conditional
child, none of which a header raise changes. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: **a header raise**: the folded value `x'` is `x` with other stored type
    arguments. -/
def Value.HdrStep (x x' : Value) : Prop :=
  ∃ (T : String) (n : Nat) (h : Option AdtHeader) (τs τs' : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    x = .adt T n false h τs vs ηs ζ φ ∧ x' = .adt T n false h τs' vs ηs ζ φ

theorem Value.HdrStep.symm {x x' : Value} (h : Value.HdrStep x x') : Value.HdrStep x' x := by
  obtain ⟨T, n, hd, τs, τs', vs, ηs, ζ, φ, rfl, rfl⟩ := h
  exact ⟨T, n, hd, τs', τs, vs, ηs, ζ, φ, rfl, rfl⟩

/-- A header raise keeps the children. -/
theorem Value.HdrStep.childAt {x x' : Value} (h : Value.HdrStep x x') (e : PathElem) :
    x'.childAt e = x.childAt e := by
  obtain ⟨T, n, hd, τs, τs', vs, ηs, ζ, φ, rfl, rfl⟩ := h
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]

/-- A header raise keeps the reads below the root. -/
theorem Value.HdrStep.read {x x' : Value} (h : Value.HdrStep x x') {e : PathElem}
    {Y : PathElems} {y : Value} (hr : Read x (e :: Y) y) : Read x' (e :: Y) y := by
  obtain ⟨c, hc, hcY⟩ := Read.cons_iff.mp hr
  exact Read.cons_iff.mpr ⟨c, by rw [h.childAt]; exact hc, hcY⟩

/-- A header raise keeps the folded spines. -/
theorem Value.HdrStep.foldedSpine {x x' : Value} (h : Value.HdrStep x x') {Y : PathElems}
    (hs : x.FoldedSpineAlong Y) : x'.FoldedSpineAlong Y := by
  obtain ⟨T, n, hd, τs, τs', vs, ηs, ζ, φ, rfl, rfl⟩ := h
  cases Y with
  | nil => trivial
  | cons e Y =>
      cases e with
      | field i => exact hs
      | var | deref | loan | cycle | bot | ifThenElse => exact hs

/-- A raised fold is no live reservation. -/
theorem Value.HdrStep.not_liveRes {x x' : Value} (h : Value.HdrStep x x') : ¬ x'.IsLiveRes := by
  obtain ⟨T, n, hd, τs, τs', vs, ηs, ζ, φ, rfl, rfl⟩ := h
  exact id

/-- A raised fold holds no live reservation. -/
theorem Value.HdrStep.not_holdsLiveRes {x x' : Value} (h : Value.HdrStep x x') :
    ¬ x'.HoldsLiveRes := by
  obtain ⟨T, n, hd, τs, τs', vs, ηs, ζ, φ, rfl, rfl⟩ := h
  exact id

/-- **The walk does not read the stored header**: a walk from a folded value is a walk from its
    raise. -/
theorem Value.StructAtD.hdrStep {lt : Bool} {x : Value} {τ u : BC.Ty} {Y : PathElems}
    (h : Value.StructAtD D lt x τ Y u) {x' : Value} (hx : Value.HdrStep x x') :
    Value.StructAtD D lt x' τ Y u := by
  induction h generalizing x' with
  | nil => exact .nil
  | tyIte hlt _ _ ih₀ ih₁ => exact .tyIte hlt (ih₀ hx) (ih₁ hx)
  | botBelow hlt => exact .botBelow hlt
  | tyMutLoan hlt _ ih => exact .tyMutLoan hlt (ih hx)
  | tyShrLoan hlt _ ih => exact .tyShrLoan hlt (ih hx)
  | tyMutLoanE _ ih => exact .tyMutLoanE (ih hx)
  | tyShrLoanE _ ih => exact .tyShrLoanE (ih hx)
  | tyResLoan hlt _ _ ih => exact .tyResLoan hlt hx.not_holdsLiveRes (ih hx)
  | resLoanCur _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, he, -⟩ := hx
      cases he
  | resBorrow _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, he, -⟩ := hx
      cases he
  | ite _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, he, -⟩ := hx
      cases he
  | vIte _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, he, -⟩ := hx
      cases he
  | vLoan hl _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := hx
      simp [Value.childAt] at hl
  | box _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, he, -⟩ := hx
      cases he
  | mutBorrow _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, he, -⟩ := hx
      cases he
  | tuple _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, he, -⟩ := hx
      cases he
  | cons hwk hυ h' _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, he, rfl⟩ := hx
      injection he with e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
      subst e₁ e₂ e₃ e₄ e₆ e₇ e₈ e₉
      exact .cons hwk hυ h'
  | variants hltV hnV hwk hυ h' _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, he, rfl⟩ := hx
      injection he with e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
      subst e₁ e₂ e₃ e₄ e₆ e₇ e₈ e₉
      exact .variants hltV hnV hwk hυ h'
  | vField _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, he, -⟩ := hx
      cases he
  | adt hT hwk hτ h' _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, he, rfl⟩ := hx
      injection he with e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
      subst e₁ e₂ e₃ e₄ e₆ e₇ e₈ e₉
      exact .adt hT hwk hτ h'

/-- `Value.StructAtD.write_equiv` below the root. -/
theorem Value.StructAtD.write_equiv_cons {lt : Bool} {v : Value} {τ u : BC.Ty}
    {P : PathElems} (h : Value.StructAtD D lt v τ P u) {x x' : Value}
    (heq : ∀ τ₁ Y u₁, Value.StructAtD D lt x τ₁ Y u₁ → Value.StructAtD D lt x' τ₁ Y u₁)
    (hxH : x'.HoldsLiveRes → x.HoldsLiveRes) :
    ∀ {e₀ : PathElem} {W₀ : PathElems} {v' : Value}, Write v (e₀ :: W₀) x' v' →
      Read v (e₀ :: W₀) x → Value.StructAtD D lt v' τ P u := by
  induction h with
  | nil =>
      intro e₀ W₀ v' hw hr
      exact .nil
  | tyIte hlt _ _ ih₀ ih₁ =>
      intro e₀ W₀ v' hw hr
      exact .tyIte hlt (ih₀ hw hr) (ih₁ hw hr)
  | botBelow hlt =>
      intro e₀ W₀ v' hw hr
      exact .botBelow hlt
  | tyMutLoan hlt _ ih =>
      intro e₀ W₀ v' hw hr
      exact .tyMutLoan hlt (ih hw hr)
  | tyShrLoan hlt _ ih =>
      intro e₀ W₀ v' hw hr
      exact .tyShrLoan hlt (ih hw hr)
  | tyMutLoanE _ ih =>
      intro e₀ W₀ v' hw hr
      exact .tyMutLoanE (ih hw hr)
  | tyShrLoanE _ ih =>
      intro e₀ W₀ v' hw hr
      exact .tyShrLoanE (ih hw hr)
  | tyResLoan hlt hres _ ih =>
      intro e₀ W₀ v' hw hr
      exact .tyResLoan hlt ((Write.headKept_tuD hw fun h n hn => Read.det hr hn ▸ hxH h) hlt hres)
        (ih hw hr)
  | @resLoanCur ℓ α₀ α τp w vis β₀ β τf τs α' τ_p τ_c β' τ_f u P hlt h' ih =>
      intro e₀ W₀ v' hw hr
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      cases e₀ with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases W₀ with
          | nil =>
              obtain rfl := Write.nil_eq_tuD hw'
              obtain rfl := Read.det hrc (.base rfl rfl)
              exact .resLoanCur hlt (heq _ _ _ h')
          | cons e₁ W₁ => exact .resLoanCur hlt (ih hw' hrc)
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @resBorrow ℓ α₀ α τp0 τp w α' τ_c β τ_f u P hlt h' ih =>
      intro e₀ W₀ v' hw hr
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      cases e₀ with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases W₀ with
          | nil =>
              obtain rfl := Write.nil_eq_tuD hw'
              obtain rfl := Read.det hrc (.base rfl rfl)
              exact .resBorrow hlt (heq _ _ _ h')
          | cons e₁ W₁ => exact .resBorrow hlt (ih hw' hrc)
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P h' ih =>
      intro e₀ W₀ v' hw hr
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      cases e₀ with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases W₀ with
          | nil =>
              obtain rfl := Write.nil_eq_tuD hw'
              obtain rfl := Read.det hrc (.base rfl rfl)
              exact .ite (heq _ _ _ h')
          | cons e₁ W₁ => exact .ite (ih hw' hrc)
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | @vIte s b w τ_i_0 τ' τ u P h' ih =>
      intro e₀ W₀ v' hw hr
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      cases e₀ with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases W₀ with
          | nil =>
              obtain rfl := Write.nil_eq_tuD hw'
              obtain rfl := Read.det hrc (.base rfl rfl)
              exact .vIte (heq _ _ _ h')
          | cons e₁ W₁ => exact .vIte (ih hw' hrc)
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | @vLoan v₀ w τ u P hl hsp hres h' ih =>
      intro e₀ W₀ v' hw hr
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      by_cases he : e₀ = .loan
      · subst he
        rw [hl] at hc
        cases hc
        have hrest : Value.StructAtD D lt c' τ P u := by
          cases W₀ with
          | nil =>
              obtain rfl := Write.nil_eq_tuD hw'
              obtain rfl := Read.det hrc (.base rfl rfl)
              exact heq _ _ _ h'
          | cons e₁ W₁ => exact ih hw' hrc
        exact .vLoan (Value.childAt_setChildTuD_self hl)
          (fun hlt => Value.foldedSpineAlong_loan_setChildTuD (hsp hlt))
          (fun h₁ => hres (Value.isLiveRes_setChildTuD.mp h₁)) hrest
      · exact .vLoan (by rw [Value.childAt_setChildTuD_ne hc (fun h => he h.symm)]; exact hl)
          (fun hlt => (Write.foldedSpineAlong_single (Write.of_cons_tuD hc hw') .loan).mpr
            (hsp hlt)) (fun h₁ => hres (Value.isLiveRes_setChildTuD.mp h₁)) h'
  | @box w τ u P h' ih =>
      intro e₀ W₀ v' hw hr
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      cases e₀ with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases W₀ with
          | nil =>
              obtain rfl := Write.nil_eq_tuD hw'
              obtain rfl := Read.det hrc (.base rfl rfl)
              exact .box (heq _ _ _ h')
          | cons e₁ W₁ => exact .box (ih hw' hrc)
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @mutBorrow ℓ α₀ α τp0 τp w β τ_p τ_c u P h' ih =>
      intro e₀ W₀ v' hw hr
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      cases e₀ with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases W₀ with
          | nil =>
              obtain rfl := Write.nil_eq_tuD hw'
              obtain rfl := Read.det hrc (.base rfl rfl)
              exact .mutBorrow (heq _ _ _ h')
          | cons e₁ W₁ => exact .mutBorrow (ih hw' hrc)
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @tuple ws τs i w τ u P hwi hτ h' ih =>
      intro e₀ W₀ v' hw hr
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      cases e₀ with
      | field j =>
          simp only [Value.childAt] at hc
          by_cases hji : j = i
          · subst hji
            rw [hwi] at hc
            cases hc
            have hrest : Value.StructAtD D lt c' τ P u := by
              cases W₀ with
              | nil =>
                  obtain rfl := Write.nil_eq_tuD hw'
                  obtain rfl := Read.det hrc (.base rfl rfl)
                  exact heq _ _ _ h'
              | cons e₁ W₁ => exact ih hw' hrc
            exact .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwi).1) hτ hrest
          · exact .tuple (by rw [List.getElem?_set_ne hji]; exact hwi) hτ h'
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @cons T n cn hd τs' vs ηs ζ φ τs υs k w υ u P hwk hυ h' ih =>
      intro e₀ W₀ v' hw hr
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      cases e₀ with
      | field j =>
          simp only [Value.childAt] at hc
          by_cases hjk : j = k
          · subst hjk
            rw [hwk] at hc
            cases hc
            have hrest : Value.StructAtD D lt c' υ P u := by
              cases W₀ with
              | nil =>
                  obtain rfl := Write.nil_eq_tuD hw'
                  obtain rfl := Read.det hrc (.base rfl rfl)
                  exact heq _ _ _ h'
              | cons e₁ W₁ => exact ih hw' hrc
            exact .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ hrest
          · exact .cons (by rw [List.getElem?_set_ne hjk]; exact hwk) hυ h'
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @variants T n cn hd τs' vs ηs ζ φ τs Vv υs k w υ u P hltV hnV hwk hυ h' ih =>
      intro e₀ W₀ v' hw hr
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      cases e₀ with
      | field j =>
          simp only [Value.childAt] at hc
          by_cases hjk : j = k
          · subst hjk
            rw [hwk] at hc
            cases hc
            have hrest : Value.StructAtD D lt c' υ P u := by
              cases W₀ with
              | nil =>
                  obtain rfl := Write.nil_eq_tuD hw'
                  obtain rfl := Read.det hrc (.base rfl rfl)
                  exact heq _ _ _ h'
              | cons e₁ W₁ => exact ih hw' hrc
            exact .variants hltV hnV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ hrest
          · exact .variants hltV hnV (by rw [List.getElem?_set_ne hjk]; exact hwk) hυ h'
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @vField T n τsF vs VF τF k w υ u P hltV hwk hυ h' ih =>
      intro e₀ W₀ v' hw hr
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      cases e₀ with
      | field j =>
          simp only [Value.childAt] at hc
          by_cases hjk : j = k
          · subst hjk
            rw [hwk] at hc
            cases hc
            have hrest : Value.StructAtD D lt c' υ P u := by
              cases W₀ with
              | nil =>
                  obtain rfl := Write.nil_eq_tuD hw'
                  obtain rfl := Read.det hrc (.base rfl rfl)
                  exact heq _ _ _ h'
              | cons e₁ W₁ => exact ih hw' hrc
            exact .vField hltV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ hrest
          · exact .vField hltV (by rw [List.getElem?_set_ne hjk]; exact hwk) hυ h'
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @adt T n cn hd τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hwk hτ h' ih =>
      intro e₀ W₀ v' hw hr
      obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
      have hrc := Read.after_child hr hc
      cases e₀ with
      | field j =>
          simp only [Value.childAt] at hc
          by_cases hjk : j = k
          · subst hjk
            rw [hwk] at hc
            cases hc
            have hrest : Value.StructAtD D lt c' τ P u := by
              cases W₀ with
              | nil =>
                  obtain rfl := Write.nil_eq_tuD hw'
                  obtain rfl := Read.det hrc (.base rfl rfl)
                  exact heq _ _ _ h'
              | cons e₁ W₁ => exact ih hw' hrc
            exact .adt hT (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hτ hrest
          · exact .adt hT (by rw [List.getElem?_set_ne hjk]; exact hwk) hτ h'
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **The walk across a write whose new node walks as the old one** (`heq`; e.g. a header raise,
    `Value.StructAtD.hdrStep`): unlike `Value.StructAtD.write_tuD`, the walk may pass through the
    written node. -/
theorem Value.StructAtD.write_equiv {lt : Bool} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt v τ P u) {W : PathElems} {x x' v' : Value}
    (hw : Write v W x' v') (hr : Read v W x)
    (heq : ∀ τ₁ Y u₁, Value.StructAtD D lt x τ₁ Y u₁ → Value.StructAtD D lt x' τ₁ Y u₁)
    (hxH : x'.HoldsLiveRes → x.HoldsLiveRes) :
    Value.StructAtD D lt v' τ P u := by
  cases W with
  | nil =>
      obtain rfl := Write.nil_eq_tuD hw
      obtain rfl := Read.det hr (.base rfl rfl)
      exact heq _ _ _ h
  | cons e₀ W₀ => exact h.write_equiv_cons heq hxH hw hr

/-! ### A header write: reads, spines, walks -/

/-- **The nodes after a header write** (`hx`): a node read after the write is the node read
    before, or (at a prefix of the raised position) the node before with the raise written
    below it. -/
theorem Write.hdr_read {root root' x x' : Value} {Z : PathElems}
    (hw : Write root Z x' root') (hr : Read root Z x) (hx : Value.HdrStep x x')
    {X : PathElems} {y' : Value} (hy : Read root' X y') :
    ∃ y, Read root X y ∧ (y' = y ∨ ∃ Z', Z = X ++ Z' ∧ Write y Z' x' y' ∧ Read y Z' x) := by
  rcases hw.read_cases hy with ⟨-, hs⟩ | ⟨S, rfl, hn⟩ | ⟨S, rfl, -, old, hold, hwo⟩
  · exact ⟨y', hs, .inl rfl⟩
  · cases S with
    | nil =>
        obtain rfl := Read.det hn (.base rfl rfl)
        exact ⟨x, by simpa using hr, .inr ⟨[], by simp, .base rfl rfl, .base rfl rfl⟩⟩
    | cons e S => exact ⟨y', hr.append (hx.symm.read hn), .inl rfl⟩
  · obtain ⟨m, hm, hmS⟩ := Read.split hr
    obtain rfl := Read.det hm hold
    exact ⟨m, hm, .inr ⟨S, rfl, hwo, hmS⟩⟩

/-- `Write.hdr_read` forward: a node read before the write, and its image. -/
theorem Write.hdr_read_fwd {root root' x x' : Value} {Z : PathElems}
    (hw : Write root Z x' root') (hr : Read root Z x) (hx : Value.HdrStep x x')
    {X : PathElems} {y : Value} (hy : Read root X y) :
    ∃ y', Read root' X y' ∧ (y' = y ∨ ∃ Z', Z = X ++ Z' ∧ Write y Z' x' y' ∧ Read y Z' x) := by
  obtain ⟨y', hy', hcase⟩ := Write.hdr_read (Write.reverse_tuD hw hr) hw.readback hx.symm hy
  refine ⟨y', hy', ?_⟩
  rcases hcase with rfl | ⟨Z', rfl, hwy, hry⟩
  · exact .inl rfl
  · exact .inr ⟨Z', rfl, Write.reverse_tuD hwy hry, hwy.readback⟩

/-- **The walk from a node and from its image after a header write** coincide. -/
theorem Value.StructAtD.hdr_node {lt : Bool} {y y' x x' : Value} {τ u : BC.Ty}
    {Y : PathElems} (hx : Value.HdrStep x x') {X Z : PathElems}
    (hcase : y' = y ∨ ∃ Z', Z = X ++ Z' ∧ Write y Z' x' y' ∧ Read y Z' x)
    (h : Value.StructAtD D lt y τ Y u) : Value.StructAtD D lt y' τ Y u := by
  rcases hcase with rfl | ⟨Z', -, hwy, hry⟩
  · exact h
  · exact h.write_equiv hwy hry (fun _ _ _ h' => h'.hdrStep hx)
      fun h' => absurd h' hx.not_holdsLiveRes

/-- **Folded spines are kept by a header write.** -/
theorem Value.FoldedSpineAlong.hdr {root root' x x' : Value} {Z : PathElems}
    (hw : Write root Z x' root') (hr : Read root Z x) (hx : Value.HdrStep x x')
    {X : PathElems} (hs : root.FoldedSpineAlong X) : root'.FoldedSpineAlong X := by
  by_cases hin : ∃ e Y, X = Z ++ e :: Y
  · obtain ⟨e, Y, rfl⟩ := hin
    obtain ⟨hsZ, hsx⟩ := (Value.FoldedSpineAlong.append_iff_tuD hr).mp hs
    exact (Value.FoldedSpineAlong.append_iff_tuD hw.readback).mpr
      ⟨Value.FoldedSpineAlong.write_tuD hsZ hw fun e' Y' h' => by simp at h',
        hx.foldedSpine hsx⟩
  · exact Value.FoldedSpineAlong.write_tuD hs hw fun e Y h' => hin ⟨e, Y, h'⟩

/-! ### Typing anchors, deep ⊥, crossability -/

/-- Proof-only: **`Q` is a field of the raised fold at `Z`**: the only typing anchors a header
    raise at `Z` changes. -/
def Value.HdrFieldAnchor (Z Q : PathElems) : Prop :=
  ∃ k, Q = Z ++ [.field k]

/-- **A typing anchor is kept by a header write**, with the walks from its node (forward), unless
    it is a field of the raised fold. -/
theorem Value.TypeAnchor.hdr {root root' x x' v : Value} {Z Q : PathElems} {τ : BC.Ty}
    (hw : Write root Z x' root') (hr : Read root Z x) (hx : Value.HdrStep x x')
    (h : root.TypeAnchor D Q v τ) :
    (∃ v', root'.TypeAnchor D Q v' τ ∧ ∀ (lt : Bool) (τ₁ : BC.Ty) (Y : PathElems)
        (u : BC.Ty), Value.StructAtD D lt v τ₁ Y u → Value.StructAtD D lt v' τ₁ Y u) ∨
      Value.HdrFieldAnchor Z Q := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  have hsp' := Value.FoldedSpineAlong.hdr hw hr hx hsp
  obtain ⟨v', hrQ', hv'⟩ := Write.hdr_read_fwd hw hr hx hrQ
  have hwalk : ∀ (lt : Bool) (τ₁ : BC.Ty) (Y : PathElems) (u : BC.Ty),
      Value.StructAtD D lt v τ₁ Y u → Value.StructAtD D lt v' τ₁ Y u :=
    fun _ _ _ _ h' => Value.StructAtD.hdr_node hx hv' h'
  obtain ⟨T₀, n₀, hd₀, τs₀, τs₀', vs₀, ηs₀, ζ₀, φ₀, rfl, rfl⟩ := hx
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, hτe⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hres, hτe⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.hdr_read_fwd hw hr ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ hrK
    rcases hn' with rfl | ⟨Z', rfl, hwZ, -⟩
    · exact .inl ⟨v', ⟨Q₀, hsp', hrQ', .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrn',
        hT, hτ⟩⟩, hwalk⟩
    · cases Z' with
      | nil => exact .inr ⟨k, by simp⟩
      | cons e Z' =>
          obtain ⟨vs', rfl⟩ := Write.adt_fwd_tuD hwZ (List.cons_ne_nil _ _)
          exact .inl ⟨v', ⟨Q₀, hsp', hrQ', .inl ⟨k, T, n, αs, θ₀, τs, vs', ηs, ζ, φ, T_d, rfl,
            hrn', hT, hτ⟩⟩, hwalk⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.hdr_read_fwd hw hr ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ hrB
    obtain ⟨c', rfl⟩ : ∃ c', n' = .activatedResBorrow α τ_p β τ_f c' := by
      rcases hn' with rfl | ⟨Z', -, hwZ, hrZ⟩
      · exact ⟨c, rfl⟩
      · cases Z' with
        | nil => cases Read.det hrZ (.base rfl rfl)
        | cons e Z' => exact Write.arb_fwd_tuD hwZ (List.cons_ne_nil _ _)
    exact .inl ⟨v', ⟨Q₀, hsp', hrQ', .inr (.inl ⟨α, τ_p, β, τ_f, c', rfl, hrn', hτe⟩)⟩, hwalk⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.hdr_read_fwd hw hr ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ hrL
    obtain ⟨c₁, rfl, hc₁, hres₁⟩ : ∃ c₁, n' = .activatedResLoan α τ_p τ_c β τ_f c₁ ∧
        c₁.FoldedSpineAlong [.loan] ∧ ¬ c₁.HoldsLiveRes := by
      rcases hn' with rfl | ⟨Z', -, hwZ, hrZ⟩
      · exact ⟨c, rfl, hcs, hres⟩
      · cases Z' with
        | nil => cases Read.det hrZ (.base rfl rfl)
        | cons e Z' =>
            obtain ⟨c₀, c', hc, hwc, rfl⟩ := Write.cons_tuD hwZ
            cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                refine ⟨c', rfl, ?_⟩
                cases Z' with
                | nil =>
                    have hrc := Read.after_child hrZ (e := .loan) rfl
                    cases Read.det hrc (.base rfl rfl)
                    simp [Value.FoldedSpineAlong] at hcs
                | cons e₁ Z' =>
                    exact ⟨(Write.foldedSpineAlong_single hwc .loan).mpr hcs,
                      fun h => hres (Write.holdsLiveRes_back hwc (fun hx _ _ => hx.elim) h)⟩
            | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc
    exact .inl ⟨v', ⟨Q₀, hsp', hrQ', .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c₁, rfl, hrn', hc₁,
      hres₁, hτe⟩)⟩, hwalk⟩

/-- Proof-only: **deep below ⊥ through a field of the raised fold**: the witnesses of
    `Value.BelowBotD` a header raise at `Z` may lose. -/
def Value.HdrFieldBelow (D : BC.DeclCtx) (root : Value) (Z S : PathElems) : Prop :=
  ∃ (Q : PathElems) (v : Value) (τ : BC.Ty) (S₁ S₂ : PathElems) (A : BC.Ty),
    Value.HdrFieldAnchor Z Q ∧ S = Q ++ S₁ ++ S₂ ∧ root.TypeAnchor D Q v τ ∧
      Value.StructAtD D true v τ S₁ (.bot A)

/-- **Deep below ⊥ is kept by a header write**, unless witnessed only at a field of the raised
    fold. -/
theorem Value.BelowBotD.hdr {root root' x x' : Value} {Z S : PathElems}
    (hw : Write root Z x' root') (hr : Read root Z x) (hx : Value.HdrStep x x')
    (h : root.BelowBotD D S) : root'.BelowBotD D S ∨ root.HdrFieldBelow D Z S := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  rcases hanc.hdr hw hr hx with ⟨v', hanc', hwalk⟩ | hQ
  · exact .inl ⟨Q, v', τ, S₁, S₂, A, rfl, hanc', hwalk _ _ _ _ hst⟩
  · exact .inr ⟨Q, v, τ, S₁, S₂, A, hQ, rfl, hanc, hst⟩

/-- Proof-only: **a crossability witness from the anchor `Q`** (`Value.CrossableD` with its
    anchor fixed). -/
def Value.CrossableDFrom (D : BC.DeclCtx) (root : Value) (Q S : PathElems) : Prop :=
  ∃ (v : Value) (τ : BC.Ty) (R P₂ : PathElems) (A : BC.Ty),
    S = Q ++ R ∧ root.TypeAnchor D Q v τ ∧ ¬ root.BelowBotD D Q ∧
      Value.StructAtD D false v τ (R ++ .deref :: P₂) (.bot A)

/-- **Crossability pulls back across a header write** (the reduction of X5): a crossing after
    the raise was a crossing before, unless it is anchored at a field of the raised fold, or its
    anchor was deep below ⊥ before only through a field of the raised fold. -/
theorem Value.CrossableD.hdr_back {root root' x x' : Value} {Z S : PathElems}
    (hw : Write root Z x' root') (hr : Read root Z x) (hx : Value.HdrStep x x')
    (h : root'.CrossableD D S) :
    root.CrossableD D S ∨ (∃ Q, Value.HdrFieldAnchor Z Q ∧ root'.CrossableDFrom D Q S) ∨
      ∃ Q, Q <+: S ∧ root.HdrFieldBelow D Z Q ∧ ¬ root'.BelowBotD D Q := by
  obtain ⟨Q, v', τ, R, P₂, A, rfl, hanc', hnd', hst'⟩ := h
  rcases hanc'.hdr (Write.reverse_tuD hw hr) hw.readback hx.symm with ⟨v, hanc, hwalk⟩ | hQ
  · by_cases hb : root.BelowBotD D Q
    · rcases hb.hdr hw hr hx with hb' | hfb
      · exact absurd hb' hnd'
      · exact .inr (.inr ⟨Q, List.prefix_append _ _, hfb, hnd'⟩)
    · exact .inl ⟨Q, v, τ, R, P₂, A, rfl, hanc, hb, hwalk _ _ _ _ hst'⟩
  · exact .inr (.inl ⟨Q, hQ, v', τ, R, P₂, A, rfl, hanc', hnd', hst'⟩)

/-! ### Loans and landing -/

/-- **A loan (or a live reservation's hard lifetime) after a header write was one before** (the
    raised node is neither). -/
theorem Value.HardLoanAt.hdr_back {root root' x x' : Value} {Z P : PathElems} {α₀ : Lifetime}
    (hw : Write root Z x' root') (hr : Read root Z x) (hx : Value.HdrStep x x')
    (h : root'.HardLoanAt P α₀) : root.HardLoanAt P α₀ := by
  obtain ⟨n', hrn', hn'⟩ := h.split_tuD
  obtain ⟨n, hrn, hcase⟩ := Write.hdr_read hw hr hx hrn'
  rcases hcase with rfl | ⟨Z', -, hwZ, hrZ⟩
  · exact Value.HardLoanAt.of_read_tuD hrn hn'
  · cases Z' with
    | nil =>
        obtain rfl := Write.nil_eq_tuD hwZ
        obtain ⟨_, _, _, _, _, _, _, _, _, -, rfl⟩ := hx
        rcases hn' with (⟨_, _, _, _, _, hx'⟩ | ⟨_, _, _, _, hx'⟩) |
            ⟨_, _, _, _, _, _, _, _, _, _, hx', -⟩
        · cases Read.det hx' (.base rfl rfl)
        · cases Read.det hx' (.base rfl rfl)
        · cases Read.det hx' (.base rfl rfl)
    | cons e Z' =>
        exact Value.HardLoanAt.of_read_tuD hrn
          (hn'.fwd_tuD (Write.reverse_tuD hwZ hrZ) (List.cons_ne_nil _ _))

/-- **A landing subject (hard or soft) after a header write was one before** (round m132D; the
    soft twin of `Value.HardLoanAt.hdr_back`: the raised node is a fold, no landing subject). -/
theorem Value.LandSubjectAt.hdr_back_m132D {root root' x x' : Value} {Z P : PathElems}
    {α₀ : Lifetime} (hw : Write root Z x' root') (hr : Read root Z x) (hx : Value.HdrStep x x')
    (h : root'.LandSubjectAt P α₀) : root.LandSubjectAt P α₀ := by
  obtain ⟨n', hrn', hn'⟩ := h.split_tuD
  obtain ⟨n, hrn, hcase⟩ := Write.hdr_read hw hr hx hrn'
  rcases hcase with rfl | ⟨Z', -, hwZ, hrZ⟩
  · exact Value.LandSubjectAt.of_read_tuD hrn hn'
  · cases Z' with
    | nil =>
        obtain rfl := Write.nil_eq_tuD hwZ
        obtain ⟨_, _, _, _, _, _, _, _, _, -, rfl⟩ := hx
        rcases hn' with ((⟨_, _, _, _, _, hx'⟩ | ⟨_, _, _, _, hx'⟩) |
            ⟨_, _, _, _, _, _, _, _, _, _, hx', -⟩) | hs
        · cases Read.det hx' (.base rfl rfl)
        · cases Read.det hx' (.base rfl rfl)
        · cases Read.det hx' (.base rfl rfl)
        · obtain ⟨m, hm, hsn⟩ := Value.softLoanAt_iff.mp hs
          obtain rfl := Read.det hm (.base rfl rfl)
          exact hsn.elim
    | cons e Z' =>
        exact Value.LandSubjectAt.of_read_tuD hrn
          (hn'.fwd_tuD (Write.reverse_tuD hwZ hrZ) (List.cons_ne_nil _ _))

/-- **Activated contents are kept by a header write** (the raised node is no activated node). -/
theorem Value.InArlArbContent.hdr {root root' x x' : Value} {Z P : PathElems}
    (hw : Write root Z x' root') (hr : Read root Z x) (hx : Value.HdrStep x x')
    (h : root.InArlArbContent P) : root'.InArlArbContent P := by
  obtain ⟨Q₀, R, u, rfl, hru, hcase⟩ := h
  obtain ⟨u', hru', hu'⟩ := Write.hdr_read_fwd hw hr hx hru
  rcases hu' with rfl | ⟨Z', -, hwZ, hrZ⟩
  · exact ⟨Q₀, R, u', rfl, hru', hcase⟩
  · cases Z' with
    | nil =>
        obtain ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ := hx
        rcases hcase with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
        · cases Read.det hrZ (.base rfl rfl)
        · cases Read.det hrZ (.base rfl rfl)
    | cons e Z' =>
        rcases hcase with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
        · obtain ⟨c', rfl⟩ := Write.arb_fwd_tuD hwZ (List.cons_ne_nil _ _)
          exact ⟨Q₀, R, _, rfl, hru', .inl ⟨α, τ_p, β, τ_f, c', rfl⟩⟩
        · obtain ⟨c', rfl⟩ := Write.arl_fwd_tuD hwZ (List.cons_ne_nil _ _)
          exact ⟨Q₀, R, _, rfl, hru', .inr ⟨α, τ_p, τ_c, β, τ_f, c', rfl⟩⟩

/-- **A hiding fold is kept by a header write** (a raise keeps the hidden lifetimes). -/
theorem Value.InsideFoldedHidingChainAlong.hdr {E : Env} {root root' x x' : Value}
    {Z P : PathElems} {α₀ : Lifetime}
    (hw : Write root Z x' root') (hr : Read root Z x) (hx : Value.HdrStep x x')
    (h : root.InsideFoldedHidingChainAlong E P α₀) :
    root'.InsideFoldedHidingChainAlong E P α₀ := by
  obtain ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hrQ, hη⟩ := h
  obtain ⟨u', hru', hu'⟩ := Write.hdr_read_fwd hw hr hx hrQ
  rcases hu' with rfl | ⟨Z', -, hwZ, hrZ⟩
  · exact ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hru', hη⟩
  · cases Z' with
    | nil =>
        obtain rfl := Write.nil_eq_tuD hwZ
        obtain rfl := Read.det hrZ (.base rfl rfl)
        obtain ⟨T₀, n₀, hd₀, τs₀, τs₀', vs₀, ηs₀, ζ₀, φ₀, he, rfl⟩ := hx
        injection he with e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
        subst e₁ e₂ e₄ e₆ e₇ e₈ e₉
        exact ⟨Q, e, S, Tau, n, αs, τs₀', υs, ηs, ζ, φ, rfl, hru', hη⟩
    | cons e' Z' =>
        obtain ⟨υs', rfl⟩ := Write.adt_fwd_tuD hwZ (List.cons_ne_nil _ _)
        exact ⟨Q, e, S, Tau, n, αs, τs, υs', ηs, ζ, φ, rfl, hru', hη⟩

/-- **Landing is kept by a header write**, unless witnessed only by deep ⊥ through a field of the
    raised fold. -/
theorem Value.LandedAt.hdr {E : Env} {root root' x x' : Value} {Z P : PathElems}
    {α₀ : Lifetime} (hw : Write root Z x' root') (hr : Read root Z x) (hx : Value.HdrStep x x')
    (h : root.LandedAt D E P α₀) : root'.LandedAt D E P α₀ ∨ root.HdrFieldBelow D Z P := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl (.inl fun hs' => hns (Value.FoldedSpineAlong.hdr (Write.reverse_tuD hw hr)
      hw.readback hx.symm hs'))
  · exact (hbb.hdr hw hr hx).imp_left fun hb => .inr (.inl hb)
  · exact .inl (.inr (.inr (.inl (harl.hdr hw hr hx))))
  · exact .inl (.inr (.inr (.inr (hfc.hdr hw hr hx))))

/-! ### P3D across a header write -/

/-- **P3D across a header write at a binding** (the reduction of the chain kind of R-WALKP3D):
    given that no tracked borrow becomes crossable through a field of the raised fold
    (`hX5`) and that a loan landed before only through such a field is landed after (`hRV`),
    every other crossing and landing carries over. Round m132D: the soft twin `hRVs` of `hRV`
    (before, the optional soft arm of `Env.P3D.update_tuD`, defaulting to the deleted row
    `Env.P3DTransportOpen.softTransport`). Not used by the simulation (no caller outside this
    file). -/
theorem Env.P3D.update_hdr {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {b : Binder}
    {root out x x' : Value} {Z : PathElems} (h : Env.P3D D L Φ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root Z x' out) (hr : Read root Z x)
    (hx : Value.HdrStep x x')
    (hX5 : ∀ (k : Nat) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.TrackedAtD L Φ k α₀ α →
      ((∃ Q, Value.HdrFieldAnchor Z Q ∧ out.CrossableDFrom D Q S) ∨
        ∃ Q, Q <+: S ∧ root.HdrFieldBelow D Z Q ∧ ¬ out.BelowBotD D Q) → False)
    (hRV : ∀ (k : Nat) (P : PathElems) (α₀ : Lifetime), out.HardLoanAt P α₀ → α₀ ∉ Φ k →
      root.HdrFieldBelow D Z P → out.LandedAt D Ω P α₀)
    (hRVs : ∀ (k : Nat) (P : PathElems) (α₀ : Lifetime), out.SoftLoanAt P α₀ → α₀ ∉ Φ k →
      root.HdrFieldBelow D Z P → out.LandedAt D Ω P α₀) :
    Env.P3D D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hC : Env.ChainSubTuD Ω (Ω.update i out) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ := hx
    exact Env.ChainSubTuD.iterate_of_envWrite (π := ⟨i, Z⟩) (.base hl hr) (.base hl hw rfl)
      (by simp [Value.hidden]) (by simp [Value.folds]) 0
  refine h.update_tuD hget (fun k S ℓ α₀ α τ_p_0 τ_p w hm htr hcr => ?_)
    (fun k P α₀ hlo hn => ?_) hC (fun k P α₀ hso hn => ?_)
  rotate_left 2
  · by_cases hfb : root.HdrFieldBelow D Z P
    · exact .inl (hRVs k P α₀ hso hn hfb)
    · exact .inr ⟨P, α₀, Value.LandSubjectAt.hdr_back_m132D hw hr hx (.inr hso), hn, fun hL =>
        (hL.hdr hw hr hx).resolve_right hfb⟩
  · rcases hcr.hdr_back hw hr hx with hcr₀ | hesc | hesc
    · obtain ⟨n, hrn, hcase⟩ := Write.hdr_read hw hr hx hm
      obtain ⟨w₀, rfl⟩ : ∃ w₀, n = .mutBorrow ℓ α₀ α τ_p_0 τ_p w₀ := by
        rcases hcase with rfl | ⟨Z', -, hwZ, hrZ⟩
        · exact ⟨w, rfl⟩
        · cases Z' with
          | nil =>
              obtain rfl := Write.nil_eq_tuD hwZ
              obtain ⟨_, _, _, _, _, _, _, _, _, -, he⟩ := hx
              cases he
          | cons e Z' =>
              exact Write.mutBorrow_fwd_tuD (Write.reverse_tuD hwZ hrZ) (List.cons_ne_nil _ _)
      exact ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hrn, htr, hcr₀⟩
    · exact (hX5 k S ℓ α₀ α τ_p_0 τ_p w hm htr (.inl hesc)).elim
    · exact (hX5 k S ℓ α₀ α τ_p_0 τ_p w hm htr (.inr hesc)).elim
  · by_cases hfb : root.HdrFieldBelow D Z P
    · exact .inl (hRV k P α₀ hlo hn hfb)
    · exact .inr ⟨P, α₀, hlo.hdr_back hw hr hx, hn, fun hL =>
        (hL.hdr hw hr hx).resolve_right hfb⟩

/-! ### Chains of header writes -/

/-- Proof-only: **a sequence of header writes** (the raises of a chain step, any order). -/
inductive Value.HdrChain : Value → Value → Prop
  | refl (v : Value) : Value.HdrChain v v
  | step {v v₁ v' x x' : Value} {Z : PathElems} : Read v Z x → Value.HdrStep x x' →
      Write v Z x' v₁ → Value.HdrChain v₁ v' → Value.HdrChain v v'

theorem Value.HdrChain.trans {v v' v'' : Value} (h : Value.HdrChain v v')
    (h' : Value.HdrChain v' v'') : Value.HdrChain v v'' := by
  induction h with
  | refl => exact h'
  | step hr hx hw _ ih => exact .step hr hx hw (ih h')

/-- Writing back the node read at a path changes nothing. -/
theorem Write.self_eq_hdr {w w' a : Value} {R : PathElems} (hr : Read w R a)
    (hw : Write w R a w') : w' = w :=
  Write.det (Write.overwrite hw hw) (Write.reverse_tuD hw hr)

/-- **A chain of header writes inside a node is one in its context.** -/
theorem Value.HdrChain.lift {a a' : Value} (h : Value.HdrChain a a') :
    ∀ {w w' : Value} {R : PathElems}, Read w R a → Write w R a' w' → Value.HdrChain w w' := by
  induction h with
  | refl a =>
      intro w w' R hr hw
      obtain rfl := Write.self_eq_hdr hr hw
      exact .refl _
  | @step a a₁ a' x x' Z hrZ hx hwZ _ ih =>
      intro w w' R hr hw
      obtain ⟨w₁, hw₁⟩ := read_write_exists hr a₁
      exact .step (hr.append hrZ) hx (Write.append hr hwZ hw₁)
        (ih hw₁.readback (Write.overwrite hw₁ hw))

/-- Proof-only: **the escapes of a header write at the binding `i` of `E` are vacuous** (the
    premises `hX5`, `hRV` of `Env.P3D.update_hdr`, for the raise of `r` into `r'` at `Z`): what
    a chain step of the walk owes at each raised fold (design F6″, F-WKC3′). -/
def Env.HdrEscFree (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (E : Env) (r r' : Value)
    (Z : PathElems) : Prop :=
  (∀ (k : Nat) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read r' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.TrackedAtD L Φ k α₀ α →
      ((∃ Q, Value.HdrFieldAnchor Z Q ∧ r'.CrossableDFrom D Q S) ∨
        ∃ Q, Q <+: S ∧ r.HdrFieldBelow D Z Q ∧ ¬ r'.BelowBotD D Q) → False) ∧
  (∀ (k : Nat) (P : PathElems) (α₀ : Lifetime), r'.HardLoanAt P α₀ → α₀ ∉ Φ k →
    r.HdrFieldBelow D Z P → r'.LandedAt D E P α₀) ∧
  ∀ (k : Nat) (P : PathElems) (α₀ : Lifetime), r'.SoftLoanAt P α₀ → α₀ ∉ Φ k →
    r.HdrFieldBelow D Z P → r'.LandedAt D E P α₀

/-- **P3D across a chain of header writes at a binding**, each with vacuous escapes. -/
theorem Env.P3D.update_hdrChain {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {b : Binder}
    {root₀ out : Value} (hget : Ω.bindings[i]? = some (b, root₀)) {r : Value}
    (hch : Value.HdrChain r out)
    (hesc : ∀ (r₁ r₂ x x' : Value) (Z : PathElems), Value.HdrChain r r₁ → Read r₁ Z x →
      Value.HdrStep x x' → Write r₁ Z x' r₂ → Env.HdrEscFree D L Φ (Ω.update i r₁) r₁ r₂ Z)
    (h : Env.P3D D L Φ (Ω.update i r)) : Env.P3D D L Φ (Ω.update i out) := by
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hget' : ∀ r₁ : Value, (Ω.update i r₁).bindings[i]? = some (b, r₁) := fun r₁ => by
    rw [Env.bindings_update Ω i r₁ hget]
    exact List.getElem?_set_self hlt
  induction hch with
  | refl => exact h
  | @step r r₁ r' x x' Z hrZ hx hwZ _ ih =>
      obtain ⟨hX5, hRV, hRVs⟩ := hesc r r₁ x x' Z (.refl _) hrZ hx hwZ
      have h₁ := h.update_hdr (hget' r) hwZ hrZ hx hX5 hRV hRVs
      rw [Env.update_update_same] at h₁
      exact ih (fun r₂ r₃ y y' Z' hc hr hy hw => hesc r₂ r₃ y y' Z' (.step hrZ hx hwZ hc) hr hy hw)
        h₁

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDWrite

@[expose] public section

/-! # P3D across a same-shape node rewrite (proof layer)

Round 35 (`reports/bc3-w1-r35.md`). A rewrite `n ↦ x` of one node keeping its children and the
parts of its head that the deep crossability reads (`Value.WalkHeadEqTuD`: the constructor and
the data the structural walk reads; `Value.AnchorHeadEqTuD`: the data a typing anchor reads)
keeps every folded spine, typing anchor, structural walk, deep ⊥ and activated content. These
are the view changes of mutable borrows, the metadata resets of loans, and the leaf steps of the
fold pass that keep a fold's header (the twins of `Env.TrackedUncrossable.envWrite_same`). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only: `x` has the children of `n`, passes the folded-spine steps `n` passes, and has
    the head the structural walk reads at `n` (the constructor; the guard of a conditional; the
    name, variant, constructed flag and hidden list of an ADT value; F6″: being a live
    reservation, and its content; fix T: holding a live reservation, at most as `n` does). -/
def Value.WalkHeadEqTuD (n x : Value) : Prop :=
  (∀ e, x.childAt e = n.childAt e) ∧ (∀ e, n.FoldedSpineAlong [e] → x.FoldedSpineAlong [e]) ∧
  (∀ s b w a t, n = .ifThenElse s b w a t → ∃ a' t', x = .ifThenElse s b w a' t') ∧
  (∀ w, n = .box w → x = .box w) ∧
  (∀ ℓ α₀ α τ0 τ w, n = .mutBorrow ℓ α₀ α τ0 τ w →
    ∃ ℓ' α₀' α' τ0' τ', x = .mutBorrow ℓ' α₀' α' τ0' τ' w) ∧
  (∀ ws, n = .tuple ws → x = .tuple ws) ∧
  (∀ T k c h τs vs ηs ζ φ, n = .adt T k c h τs vs ηs ζ φ →
    ∃ h' τs' ζ' φ', x = .adt T k c h' τs' vs ηs ζ' φ') ∧
  (¬ n.IsLiveRes → ¬ x.IsLiveRes) ∧
  (∀ ℓ α₀ α τp w vis β₀ β τf τs, n = .resLoan true ℓ α₀ α τp w vis β₀ β τf τs →
    ∃ ℓ' α₀' α' τp' vis' β₀' β' τf' τs', x = .resLoan true ℓ' α₀' α' τp' w vis' β₀' β' τf' τs') ∧
  (x.HoldsLiveRes → n.HoldsLiveRes) ∧
  (∀ T k τs vs V, n = .variants T k τs vs V → ∃ τs' V', x = .variants T k τs' vs V')

/-- Proof-only: `x` keeps what a typing anchor reads at `n`: a folded value's header lifetime
    arguments, type arguments and hidden list; an activated reserved borrow's or loan's future
    type (and the borrow's promise; its view only labels the anchor's type, which the walk to a
    `⊥` does not read, `Value.StructAtD.mutBorrowTy_tuD`). -/
def Value.AnchorHeadEqTuD (n x : Value) : Prop :=
  (∀ T k αs θ₀ τs vs ηs ζ φ, n = .adt T k false (some (αs, θ₀)) τs vs ηs ζ φ →
    ∃ θ₀' ζ' φ', x = .adt T k false (some (αs, θ₀')) τs vs ηs ζ' φ') ∧
  (∀ α τ_p β τ_f c, n = .activatedResBorrow α τ_p β τ_f c →
    ∃ α' β', x = .activatedResBorrow α' τ_p β' τ_f c) ∧
  (∀ α τ_p τ_c β τ_f c, n = .activatedResLoan α τ_p τ_c β τ_f c →
    ∃ α' τ_p' τ_c' β', x = .activatedResLoan α' τ_p' τ_c' β' τ_f c)

/-- The walk to a `⊥` from a mutable-borrow type does not read the borrow type's region. -/
theorem Value.StructAtD.mutBorrowTy_tuD {lt : Bool} {v : Value} {β β' : Option BC.LftVar}
    {a b A : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt v (.mutBorrow β a b) P (.bot A)) :
    Value.StructAtD D lt v (.mutBorrow β' a b) P (.bot A) := by
  generalize hτ : BC.Ty.mutBorrow β a b = τ at h
  generalize hu : BC.Ty.bot A = u at h
  induction h with
  | nil => subst hu; cases hτ
  | tyIte => cases hτ
  | botBelow => cases hτ
  | tyMutLoan => cases hτ
  | tyShrLoan => cases hτ
  | tyMutLoanE => cases hτ
  | tyShrLoanE => cases hτ
  | tyResLoan => cases hτ
  | resLoanCur => cases hτ
  | ite => cases hτ
  | vIte _ ih => exact .vIte (ih hτ hu)
  | vLoan hc hsp hres _ ih => exact .vLoan hc hsp hres (ih hτ hu)
  | box => cases hτ
  | mutBorrow h' =>
      cases hτ
      subst hu
      exact .mutBorrow h'
  | resBorrow => cases hτ
  | tuple => cases hτ
  | cons => cases hτ
  | variants => cases hτ
  | vField _ _ hty _ =>
      subst hτ
      cases hty
  | adt => cases hτ

/-- **The structural walk passes a same-shape node.** -/
theorem Value.StructAtD.of_headEq_tuD {lt : Bool} {n x : Value} {τ u : BC.Ty}
    {P : PathElems} (h : Value.StructAtD D lt n τ P u) (hH : Value.WalkHeadEqTuD n x) :
    Value.StructAtD D lt x τ P u := by
  obtain ⟨hc, hs, hite, hbox, hmb, htup, hadt, hlr, hrl, hhl, hvar⟩ := hH
  induction h with
  | nil => exact .nil
  | tyIte hlt _ _ ih₀ ih₁ =>
      exact .tyIte hlt (ih₀ hc hs hite hbox hmb htup hadt hlr hrl hhl hvar)
        (ih₁ hc hs hite hbox hmb htup hadt hlr hrl hhl hvar)
  | botBelow hlt => exact .botBelow hlt
  | tyMutLoan hlt _ ih => exact .tyMutLoan hlt (ih hc hs hite hbox hmb htup hadt hlr hrl hhl hvar)
  | tyShrLoan hlt _ ih => exact .tyShrLoan hlt (ih hc hs hite hbox hmb htup hadt hlr hrl hhl hvar)
  | tyMutLoanE _ ih => exact .tyMutLoanE (ih hc hs hite hbox hmb htup hadt hlr hrl hhl hvar)
  | tyShrLoanE _ ih => exact .tyShrLoanE (ih hc hs hite hbox hmb htup hadt hlr hrl hhl hvar)
  | tyResLoan hlt hres _ ih =>
      exact .tyResLoan hlt (fun h => hres (hhl h)) (ih hc hs hite hbox hmb htup hadt hlr hrl hhl hvar)
  | resLoanCur hlt h' =>
      obtain ⟨ℓ', α₀', α', τp', vis', β₀', β', τf', τs', rfl⟩ := hrl _ _ _ _ _ _ _ _ _ _ rfl
      exact .resLoanCur hlt h'
  | ite h' =>
      obtain ⟨a', t', rfl⟩ := hite _ _ _ _ _ rfl
      exact .ite h'
  | vIte h' =>
      obtain ⟨a', t', rfl⟩ := hite _ _ _ _ _ rfl
      exact .vIte h'
  | vLoan hl hsp hres h' =>
      exact .vLoan (by rw [hc]; exact hl) (fun hlt => hs _ (hsp hlt)) (hlr hres) h'
  | box h' =>
      rw [hbox _ rfl]
      exact .box h'
  | mutBorrow h' =>
      obtain ⟨ℓ', α₀', α', τ0', τ', rfl⟩ := hmb _ _ _ _ _ _ rfl
      exact .mutBorrow h'
  | resBorrow hlt h' =>
      obtain ⟨ℓ', α₀', α', τ0', τ', rfl⟩ := hmb _ _ _ _ _ _ rfl
      exact .resBorrow hlt h'
  | tuple hw hτ h' =>
      rw [htup _ rfl]
      exact .tuple hw hτ h'
  | cons hw hυ h' =>
      obtain ⟨h₁, τs₁, ζ₁, φ₁, rfl⟩ := hadt _ _ _ _ _ _ _ _ _ rfl
      exact .cons hw hυ h'
  | variants hltV hnV hw hυ h' =>
      obtain ⟨h₁, τs₁, ζ₁, φ₁, rfl⟩ := hadt _ _ _ _ _ _ _ _ _ rfl
      exact .variants hltV hnV hw hυ h'
  | vField hltV hw hυ h' =>
      obtain ⟨τs₁, V₁, rfl⟩ := hvar _ _ _ _ _ rfl
      exact .vField hltV hw hυ h'
  | adt hT hw hτ h' =>
      obtain ⟨h₁, τs₁, ζ₁, φ₁, rfl⟩ := hadt _ _ _ _ _ _ _ _ _ rfl
      exact .adt hT hw hτ h'

/-- **A node read after a same-children rewrite**: the new node, the old one, or the old one written
    strictly below. -/
theorem Write.read_same_tuD {root root' x n m : Value} {W R : PathElems}
    (hw : Write root W x root') (hr : Read root W n) (hc : ∀ e, x.childAt e = n.childAt e)
    (hm : Read root R m) :
    ∃ m', Read root' R m' ∧ ((W = R ∧ m = n ∧ m' = x) ∨ m' = m ∨
      ∃ Z, W = R ++ Z ∧ Z ≠ [] ∧ Write m Z x m') := by
  by_cases hWR : W <+: R
  · obtain ⟨T, rfl⟩ := hWR
    cases T with
    | nil =>
        rw [List.append_nil] at hm ⊢
        obtain rfl := Read.det hm hr
        exact ⟨x, hw.readback, .inl ⟨rfl, rfl, rfl⟩⟩
    | cons e Y =>
        obtain ⟨n', hrn, hrest⟩ := Read.split hm
        obtain rfl := Read.det hrn hr
        obtain ⟨c, hce, hcY⟩ := Read.cons_iff.mp hrest
        refine ⟨m, hw.readback.append (Read.cons_iff.mpr ⟨c, by rw [hc]; exact hce, hcY⟩),
          .inr (.inl rfl)⟩
  · obtain ⟨m', hrm, hm'⟩ := Write.read_not_below_tuD hw hm hWR
    exact ⟨m', hrm, .inr hm'⟩

/-- **The structural walk is kept by a same-shape rewrite**, anywhere. -/
theorem Value.StructAtD.write_same_tuD {lt : Bool} {v : Value} {τ : BC.Ty} {P : PathElems}
    {u : BC.Ty} (h : Value.StructAtD D lt v τ P u) {W : PathElems} {x v' n : Value}
    (hw : Write v W x v') (hr : Read v W n) (hH : Value.WalkHeadEqTuD n x) :
    Value.StructAtD D lt v' τ P u := by
  induction h generalizing W v' with
  | nil => exact .nil
  | tyIte hlt h₀ h₁ ih₀ ih₁ =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.tyIte hlt h₀ h₁).of_headEq_tuD hH
      | cons e₀ W₀ =>
          exact .tyIte hlt (ih₀ hw hr) (ih₁ hw hr)
  | tyMutLoan hlt h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.tyMutLoan hlt h').of_headEq_tuD hH
      | cons e₀ W₀ => exact .tyMutLoan hlt (ih hw hr)
  | tyShrLoan hlt h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.tyShrLoan hlt h').of_headEq_tuD hH
      | cons e₀ W₀ => exact .tyShrLoan hlt (ih hw hr)
  | botBelow hlt => exact .botBelow hlt
  | tyMutLoanE h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.tyMutLoanE h').of_headEq_tuD hH
      | cons e₀ W₀ => exact .tyMutLoanE (ih hw hr)
  | tyShrLoanE h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.tyShrLoanE h').of_headEq_tuD hH
      | cons e₀ W₀ => exact .tyShrLoanE (ih hw hr)
  | tyResLoan hlt hres h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.tyResLoan hlt hres h').of_headEq_tuD hH
      | cons e₀ W₀ =>
          exact .tyResLoan hlt
            ((Write.headKept_tuD (lt := lt) hw fun hx m hm =>
              Read.det hr hm ▸ hH.2.2.2.2.2.2.2.2.2.1 hx) hlt hres) (ih hw hr)
  | @resLoanCur ℓ α₀ α τp w vis β₀ β τf τs α' τ_p τ_c β' τ_f u P hlt h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.resLoanCur (α' := α') (τ_p := τ_p) (β' := β') (τ_f := τ_f) hlt
            h').of_headEq_tuD hH
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have hr' := Read.after_child hr rfl
              cases W₀ with
              | nil =>
                  obtain rfl := Write.nil_eq_tuD hw'
                  obtain rfl := Read.det hr' (.base rfl rfl)
                  exact .resLoanCur hlt (h'.of_headEq_tuD hH)
              | cons e₁ W₁ => exact .resLoanCur hlt (ih hw' hr')
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.ite h').of_headEq_tuD hH
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have hr' := Read.after_child hr rfl
              cases W₀ with
              | nil =>
                  obtain rfl := Write.nil_eq_tuD hw'
                  obtain rfl := Read.det hr' (.base rfl rfl)
                  exact .ite (h'.of_headEq_tuD hH)
              | cons e₁ W₁ => exact .ite (ih hw' hr')
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | @vIte s b w τ_i_0 τ' τ u P h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.vIte h').of_headEq_tuD hH
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have hr' := Read.after_child hr rfl
              cases W₀ with
              | nil =>
                  obtain rfl := Write.nil_eq_tuD hw'
                  obtain rfl := Read.det hr' (.base rfl rfl)
                  exact .vIte (h'.of_headEq_tuD hH)
              | cons e₁ W₁ => exact .vIte (ih hw' hr')
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | @vLoan v₀ w τ u P hl hsp hres h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.vLoan hl hsp hres h').of_headEq_tuD hH
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain rfl := Value.childAt_eq_loan_tuD hl hc
          rw [hl] at hc
          cases hc
          have hr' := Read.after_child hr hl
          refine .vLoan (Value.childAt_setChildTuD_self hl)
            (fun hlt => Value.foldedSpineAlong_loan_setChildTuD (hsp hlt))
            (fun h₁ => hres (Value.isLiveRes_setChildTuD.mp h₁)) ?_
          cases W₀ with
          | nil =>
              obtain rfl := Write.nil_eq_tuD hw'
              obtain rfl := Read.det hr' (.base rfl rfl)
              exact h'.of_headEq_tuD hH
          | cons e₁ W₁ => exact ih hw' hr'
  | @box w τ u P h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.box h').of_headEq_tuD hH
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have hr' := Read.after_child hr rfl
              cases W₀ with
              | nil =>
                  obtain rfl := Write.nil_eq_tuD hw'
                  obtain rfl := Read.det hr' (.base rfl rfl)
                  exact .box (h'.of_headEq_tuD hH)
              | cons e₁ W₁ => exact .box (ih hw' hr')
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @mutBorrow ℓ α₀ α τp0 τp w β τ_p τ_c u P h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.mutBorrow h').of_headEq_tuD hH
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have hr' := Read.after_child hr rfl
              cases W₀ with
              | nil =>
                  obtain rfl := Write.nil_eq_tuD hw'
                  obtain rfl := Read.det hr' (.base rfl rfl)
                  exact .mutBorrow (h'.of_headEq_tuD hH)
              | cons e₁ W₁ => exact .mutBorrow (ih hw' hr')
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @resBorrow ℓ α₀ α τp0 τp w α' τ_c β τ_f u P hlt h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.resBorrow (α' := α') (β := β) (τ_f := τ_f) hlt h').of_headEq_tuD
            hH
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have hr' := Read.after_child hr rfl
              cases W₀ with
              | nil =>
                  obtain rfl := Write.nil_eq_tuD hw'
                  obtain rfl := Read.det hr' (.base rfl rfl)
                  exact .resBorrow hlt (h'.of_headEq_tuD hH)
              | cons e₁ W₁ => exact .resBorrow hlt (ih hw' hr')
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @tuple ws τs i w τ u P hwi hτ h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.tuple hwi hτ h').of_headEq_tuD hH
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hji : j = i
              · subst hji
                rw [hwi] at hc
                cases hc
                have hr' := Read.after_child hr
                  (show (Value.tuple ws).childAt (.field j) = some w from hwi)
                refine .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwi).1) hτ ?_
                cases W₀ with
                | nil =>
                    obtain rfl := Write.nil_eq_tuD hw'
                    obtain rfl := Read.det hr' (.base rfl rfl)
                    exact h'.of_headEq_tuD hH
                | cons e₁ W₁ => exact ih hw' hr'
              · exact .tuple (by rw [List.getElem?_set_ne hji]; exact hwi) hτ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @cons T k cn hd τs' vs ηs ζ φ τs υs i w υ u P hwk hυ h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.cons hwk hυ h').of_headEq_tuD hH
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hji : j = i
              · subst hji
                rw [hwk] at hc
                cases hc
                have hr' := Read.after_child hr
                  (show (Value.adt T k cn hd τs' vs ηs ζ φ).childAt (.field j) = some w from hwk)
                refine .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ ?_
                cases W₀ with
                | nil =>
                    obtain rfl := Write.nil_eq_tuD hw'
                    obtain rfl := Read.det hr' (.base rfl rfl)
                    exact h'.of_headEq_tuD hH
                | cons e₁ W₁ => exact ih hw' hr'
              · exact .cons (by rw [List.getElem?_set_ne hji]; exact hwk) hυ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @variants T k cn hd τs' vs ηs ζ φ τs Vv υs i w υ u P hltV hnV hwk hυ h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.variants hltV hnV hwk hυ h').of_headEq_tuD hH
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hji : j = i
              · subst hji
                rw [hwk] at hc
                cases hc
                have hr' := Read.after_child hr
                  (show (Value.adt T k cn hd τs' vs ηs ζ φ).childAt (.field j) = some w from hwk)
                refine .variants hltV hnV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ ?_
                cases W₀ with
                | nil =>
                    obtain rfl := Write.nil_eq_tuD hw'
                    obtain rfl := Read.det hr' (.base rfl rfl)
                    exact h'.of_headEq_tuD hH
                | cons e₁ W₁ => exact ih hw' hr'
              · exact .variants hltV hnV (by rw [List.getElem?_set_ne hji]; exact hwk) hυ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @vField T k τsF vs VF τF i w υ u P hltV hwk hυ h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.vField hltV hwk hυ h').of_headEq_tuD hH
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hji : j = i
              · subst hji
                rw [hwk] at hc
                cases hc
                have hr' := Read.after_child hr
                  (show (Value.variants T k τsF vs VF).childAt (.field j) = some w from hwk)
                refine .vField hltV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ ?_
                cases W₀ with
                | nil =>
                    obtain rfl := Write.nil_eq_tuD hw'
                    obtain rfl := Read.det hr' (.base rfl rfl)
                    exact h'.of_headEq_tuD hH
                | cons e₁ W₁ => exact ih hw' hr'
              · exact .vField hltV (by rw [List.getElem?_set_ne hji]; exact hwk) hυ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | @adt T k cn hd τs' vs ηs ζ φ T_d αsT τsT i w τ u P hT hwk hτ h' ih =>
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact (Value.StructAtD.adt hT hwk hτ h').of_headEq_tuD hH
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | field j =>
              simp only [Value.childAt] at hc
              by_cases hji : j = i
              · subst hji
                rw [hwk] at hc
                cases hc
                have hr' := Read.after_child hr
                  (show (Value.adt T k cn hd τs' vs ηs ζ φ).childAt (.field j) = some w from hwk)
                refine .adt hT (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hτ ?_
                cases W₀ with
                | nil =>
                    obtain rfl := Write.nil_eq_tuD hw'
                    obtain rfl := Read.det hr' (.base rfl rfl)
                    exact h'.of_headEq_tuD hH
                | cons e₁ W₁ => exact ih hw' hr'
              · exact .adt hT (by rw [List.getElem?_set_ne hji]; exact hwk) hτ h'
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **Folded spines are kept by a same-shape rewrite.** -/
theorem Value.FoldedSpineAlong.write_same_tuD : ∀ {P : PathElems} {v : Value} {W : PathElems}
    {x v' n : Value}, v.FoldedSpineAlong P → Write v W x v' → Read v W n →
    Value.WalkHeadEqTuD n x → v'.FoldedSpineAlong P
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | e :: P, v, W, x, v', n, h, hw, hr, hH => by
      obtain ⟨hs, c, hc, hP⟩ := Value.foldedSpineAlong_cons_iff.mp h
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          exact Value.foldedSpineAlong_cons_iff.mpr ⟨hH.2.1 e hs, c, by rw [hH.1]; exact hc, hP⟩
      | cons e' W =>
          refine Value.foldedSpineAlong_cons_iff.mpr
            ⟨(Write.foldedSpineAlong_single hw e).mpr hs, ?_⟩
          obtain ⟨c₀, c', hc₀, hw', rfl⟩ := Write.cons_tuD hw
          by_cases he : e = e'
          · subst he
            rw [hc] at hc₀
            cases hc₀
            exact ⟨c', Value.childAt_setChildTuD_self hc,
              Value.FoldedSpineAlong.write_same_tuD hP hw' (Read.after_child hr hc) hH⟩
          · exact ⟨c, by rw [Value.childAt_setChildTuD_ne hc₀ he]; exact hc, hP⟩

/-- **A typing anchor is kept by a same-shape rewrite**, with every structural walk from its
    node. -/
theorem Value.TypeAnchor.write_same_tuD {root root' x n v : Value} {W Q : PathElems}
    {τ : BC.Ty} (h : root.TypeAnchor D Q v τ) (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x) :
    ∃ v' τ', root'.TypeAnchor D Q v' τ' ∧
      ∀ lt P A, Value.StructAtD D lt v τ P (.bot A) → Value.StructAtD D lt v' τ' P (.bot A) := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  have hsp' := Value.FoldedSpineAlong.write_same_tuD hsp hw hr hH
  obtain ⟨v', hrQ', hv'⟩ := Write.read_same_tuD hw hr hH.1 hrQ
  have hwalk : ∀ lt P A, Value.StructAtD D lt v τ P (.bot A) →
      Value.StructAtD D lt v' τ P (.bot A) := by
    intro lt P A hst
    rcases hv' with ⟨rfl, rfl, rfl⟩ | rfl | ⟨Z, rfl, -, hwZ⟩
    · exact hst.of_headEq_tuD hH
    · exact hst
    · obtain ⟨m, hrm, hrest⟩ := Read.split hr
      obtain rfl := Read.det hrm hrQ
      exact hst.write_same_tuD hwZ hrest hH
  rcases hcase with ⟨k, T, m, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, hτe⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hres, hτe⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrK
    obtain ⟨θ₁, vs', ζ₁, φ₁, rfl⟩ : ∃ θ₁ vs' ζ₁ φ₁,
        n' = .adt T m false (some (αs, θ₁)) τs vs' ηs ζ₁ φ₁ := by
      rcases hn' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · obtain ⟨θ₁, ζ₁, φ₁, he⟩ := hA.1 _ _ _ _ _ _ _ _ _ rfl
        exact ⟨θ₁, vs, ζ₁, φ₁, he⟩
      · exact ⟨θ₀, vs, ζ, φ, rfl⟩
      · obtain ⟨vs', he⟩ := Write.adt_fwd_tuD hwZ hZ
        exact ⟨θ₀, vs', ζ, φ, he⟩
    exact ⟨v', τ, ⟨Q₀, hsp', hrQ', .inl ⟨k, T, m, αs, θ₁, τs, vs', ηs, ζ₁, φ₁, T_d, rfl, hrn', hT,
      hτ⟩⟩, hwalk⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrB
    obtain ⟨α₁, β₁, c', rfl⟩ : ∃ α₁ β₁ c', n' = .activatedResBorrow α₁ τ_p β₁ τ_f c' := by
      rcases hn' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · obtain ⟨α₁, β₁, he⟩ := hA.2.1 _ _ _ _ _ rfl
        exact ⟨α₁, β₁, c, he⟩
      · exact ⟨α, β, c, rfl⟩
      · obtain ⟨c', he⟩ := Write.arb_fwd_tuD hwZ hZ
        exact ⟨α, β, c', he⟩
    subst hτe
    exact ⟨v', .mutBorrow β₁ τ_f τ_p, ⟨Q₀, hsp', hrQ', .inr (.inl ⟨α₁, τ_p, β₁, τ_f, c', rfl, hrn',
      rfl⟩)⟩, fun lt P A hst => (hwalk lt P A hst).mutBorrowTy_tuD⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrL
    obtain ⟨α₁, τ_p₁, τ_c₁, β₁, c₁, rfl⟩ : ∃ α₁ τ_p₁ τ_c₁ β₁ c₁,
        n' = .activatedResLoan α₁ τ_p₁ τ_c₁ β₁ τ_f c₁ := by
      rcases hn' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · obtain ⟨α₁, τ_p₁, τ_c₁, β₁, he⟩ := hA.2.2 _ _ _ _ _ _ rfl
        exact ⟨α₁, τ_p₁, τ_c₁, β₁, c, he⟩
      · exact ⟨α, τ_p, τ_c, β, c, rfl⟩
      · obtain ⟨c', he⟩ := Write.arl_fwd_tuD hwZ hZ
        exact ⟨α, τ_p, τ_c, β, c', he⟩
    have hrc : Read root (Q₀ ++ [.loan]) c := hrL.append (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩)
    obtain ⟨c₂, hrc₂, hc₂⟩ := Write.read_same_tuD hw hr hH.1 hrc
    have hrc₁ : Read root' (Q₀ ++ [.loan]) c₁ :=
      hrn'.append (Read.cons_iff.mpr ⟨c₁, rfl, .base rfl rfl⟩)
    obtain rfl := Read.det hrc₂ hrc₁
    refine ⟨v', τ, ⟨Q₀, hsp', hrQ', .inr (.inr ⟨α₁, τ_p₁, τ_c₁, β₁, τ_f, c₂, rfl, hrn', ?_, ?_,
      hτe⟩)⟩, hwalk⟩
    · rcases hc₂ with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · exact hH.2.1 _ hcs
      · exact hcs
      · cases Z with
        | nil => exact absurd rfl hZ
        | cons e₁ Z => exact (Write.foldedSpineAlong_single hwZ .loan).mpr hcs
    · rcases hc₂ with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, hWZ, -, hwZ⟩
      · exact fun h => hres (hH.2.2.2.2.2.2.2.2.2.1 h)
      · exact hres
      · refine fun h => hres (Write.holdsLiveRes_back hwZ (fun hx m hm => ?_) h)
        obtain rfl := Read.det (hWZ ▸ hr) (hrc.append hm)
        exact hH.2.2.2.2.2.2.2.2.2.1 hx

/-- **Deep below ⊥ is kept by a same-shape rewrite.** -/
theorem Value.BelowBotD.write_same_tuD {root root' x n : Value} {W S : PathElems}
    (h : root.BelowBotD D S) (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x) : root'.BelowBotD D S := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  obtain ⟨v', τ', hanc', hwalk⟩ := hanc.write_same_tuD hw hr hH hA
  exact ⟨Q, v', τ', S₁, S₂, A, rfl, hanc', hwalk _ _ _ hst⟩

/-- **Activated contents are kept by a same-shape rewrite.** -/
theorem Value.InArlArbContent.write_same_tuD {root root' x n : Value} {W P : PathElems}
    (h : root.InArlArbContent P) (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x) :
    root'.InArlArbContent P := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  obtain ⟨u', hru', hu'⟩ := Write.read_same_tuD hw hr hH.1 hru
  refine ⟨Q₀, R, u', rfl, hru', ?_⟩
  rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · rcases hu' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · obtain ⟨α₁, β₁, he⟩ := hA.2.1 _ _ _ _ _ rfl
      exact .inl ⟨_, _, _, _, _, he⟩
    · exact .inl ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨c', he⟩ := Write.arb_fwd_tuD hwZ hZ
      exact .inl ⟨_, _, _, _, _, he⟩
  · rcases hu' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · obtain ⟨α₁, τ_p₁, τ_c₁, β₁, he⟩ := hA.2.2 _ _ _ _ _ _ rfl
      exact .inr ⟨_, _, _, _, _, _, he⟩
    · exact .inr ⟨_, _, _, _, _, _, rfl⟩
    · obtain ⟨c', he⟩ := Write.arl_fwd_tuD hwZ hZ
      exact .inr ⟨_, _, _, _, _, _, he⟩

/-- **The hiding-chain fold of a path is kept by a same-shape rewrite.** -/
theorem Value.InsideFoldedHidingChainAlong.write_same_tuD {E : Env} {root root' x n : Value}
    {W P : PathElems} {α₀ : Lifetime} (h : root.InsideFoldedHidingChainAlong E P α₀)
    (hw : Write root W x root') (hr : Read root W n) (hH : Value.WalkHeadEqTuD n x) :
    root'.InsideFoldedHidingChainAlong E P α₀ := by
  obtain ⟨Q, e, S, T, k, αs, τs, υs, ηs, ζ, φ, rfl, hrQ, hη⟩ := h
  obtain ⟨u', hru', hu'⟩ := Write.read_same_tuD hw hr hH.1 hrQ
  rcases hu' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
  · obtain ⟨h', τs', ζ', φ', he⟩ := hH.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ rfl
    rw [he] at hru'
    exact ⟨Q, e, S, T, k, h', τs', υs, ηs, ζ', φ', rfl, hru', hη⟩
  · exact ⟨Q, e, S, T, k, αs, τs, υs, ηs, ζ, φ, rfl, hru', hη⟩
  · obtain ⟨υs', rfl⟩ := Write.adt_fwd_tuD hwZ hZ
    exact ⟨Q, e, S, T, k, αs, τs, υs', ηs, ζ, φ, rfl, hru', hη⟩

/-- **Crossability pulls back across a same-shape rewrite** (both ways same-shape), with the
    crossed borrow read before at the same path: with the same head, or (when the rewritten node is
    the borrow itself) the rewritten node. -/
theorem Value.CrossableD.write_back_same_tuD {root root' x n : Value} {W S : PathElems}
    (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) (hA' : Value.AnchorHeadEqTuD x n)
    (hc : root'.CrossableD D S) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hm : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    root.CrossableD D S ∧ ((W = S ∧ x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ Read root S n) ∨
      ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀)) := by
  obtain ⟨Q, v, τ, R, P₂, A, rfl, hanc, hnd, hst⟩ := hc
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  obtain ⟨v₀, τ₀, hanc₀, hwalk⟩ := hanc.write_same_tuD hwr hrx hH' hA'
  refine ⟨⟨Q, v₀, τ₀, R, P₂, A, rfl, hanc₀,
    fun hb => hnd (hb.write_same_tuD hw hr hH hA), hwalk _ _ _ hst⟩, ?_⟩
  obtain ⟨m', hrm, hm'⟩ := Write.read_same_tuD hwr hrx hH'.1 hm
  rcases hm' with ⟨hWS, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
  · exact .inl ⟨hWS, rfl, hrm⟩
  · exact .inr ⟨w, hrm⟩
  · obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
    exact .inr ⟨w₀, hrm⟩

/-- **A loan after a same-shape rewrite** was a loan before at the same path (`hL`: when the
    rewritten node is a loan, it was one of the same initial lifetime), and its landing carries
    over. -/
theorem Value.LoanAt.write_back_same_tuD {E : Env} {root root' x n : Value} {W P : PathElems}
    {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) (hA' : Value.AnchorHeadEqTuD x n)
    (hL : x.LoanAt [] α₀ → n.LoanAt [] α₀) (h : root'.LoanAt P α₀) :
    root.LoanAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  refine ⟨?_, fun hl => ?_⟩
  · obtain ⟨m, hrm, hm⟩ := h.split_tuD
    obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
    rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · exact Value.LoanAt.of_read_tuD hrm' (hL hm)
    · exact Value.LoanAt.of_read_tuD hrm' hm
    · exact Value.LoanAt.of_read_tuD hrm' (hm.fwd_tuD hwZ hZ)
  · rcases hl with hns | hbb | harl | hfc
    · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_same_tuD hs' hwr hrx hH')
    · exact .inr (.inl (hbb.write_same_tuD hw hr hH hA))
    · exact .inr (.inr (.inl (harl.write_same_tuD hw hr hH hA)))
    · exact .inr (.inr (.inr (hfc.write_same_tuD hw hr hH)))

/-- **A hard loan after a same-shape rewrite** was a hard loan before at the same path (`hL`:
    when the rewritten node is a hard loan, it was one of the same lifetime), and its landing
    carries over (F6″ subjects). -/
theorem Value.HardLoanAt.write_back_same_tuD {E : Env} {root root' x n : Value}
    {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) (hA' : Value.AnchorHeadEqTuD x n)
    (hL : x.HardLoanAt [] α₀ → n.HardLoanAt [] α₀) (h : root'.HardLoanAt P α₀) :
    root.HardLoanAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀) := by
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  refine ⟨?_, fun hl => ?_⟩
  · obtain ⟨m, hrm, hm⟩ := h.split_tuD
    obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
    rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · exact Value.HardLoanAt.of_read_tuD hrm' (hL hm)
    · exact Value.HardLoanAt.of_read_tuD hrm' hm
    · exact Value.HardLoanAt.of_read_tuD hrm' (hm.fwd_tuD hwZ hZ)
  · rcases hl with hns | hbb | harl | hfc
    · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_same_tuD hs' hwr hrx hH')
    · exact .inr (.inl (hbb.write_same_tuD hw hr hH hA))
    · exact .inr (.inr (.inl (harl.write_same_tuD hw hr hH hA)))
    · exact .inr (.inr (.inr (hfc.write_same_tuD hw hr hH)))

/-- **A landing subject after a same-shape rewrite** (K11″ D5, the soft twin of
    `Value.HardLoanAt.write_back_same_tuD`; `hS`: when the rewritten node is a soft node, it was
    one of the same trigger lifetime). -/
theorem Value.LandSubjectAt.write_back_same_tuD {E : Env} {root root' x n : Value}
    {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) (hA' : Value.AnchorHeadEqTuD x n)
    (hL : x.HardLoanAt [] α₀ → n.HardLoanAt [] α₀) (hS : x.SoftNode α₀ → n.SoftNode α₀)
    (h : root'.LandSubjectAt P α₀) :
    root.LandSubjectAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀) := by
  rcases h with h | h
  · obtain ⟨h₀, hl⟩ := Value.HardLoanAt.write_back_same_tuD (E := E) hw hr hH hA hH' hA' hL h
    exact ⟨.inl h₀, hl⟩
  have hwr := Write.reverse_tuD hw hr
  have hrx := hw.readback
  refine ⟨?_, fun hl => ?_⟩
  · obtain ⟨m, hrm, hm⟩ := Value.softLoanAt_iff.mp h
    obtain ⟨m', hrm', hm'⟩ := Write.read_same_tuD hwr hrx hH'.1 hrm
    refine .inr (Value.softLoanAt_iff.mpr ⟨m', hrm', ?_⟩)
    rcases hm' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · exact hS hm
    · exact hm
    · exact hm.fwd_tuD hwZ hZ
  · rcases hl with hns | hbb | harl | hfc
    · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_same_tuD hs' hwr hrx hH')
    · exact .inr (.inl (hbb.write_same_tuD hw hr hH hA))
    · exact .inr (.inr (.inl (harl.write_same_tuD hw hr hH hA)))
    · exact .inr (.inr (.inr (hfc.write_same_tuD hw hr hH)))

/-- **P3D across a same-shape rewrite of a node of one binding** (both ways same-shape): the twin
    of `Env.TrackedUncrossable.envWrite_same`. When the rewritten node is a mutable borrow, a
    tracked new head was a tracked old head (`hview`); when it is a loan, it keeps its initial
    lifetime (`hL`). -/
theorem Env.P3D.update_same_tuD {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {b : Binder}
    {root out x n : Value} {W : PathElems} (h : Env.P3D D L Φ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out) (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) (hA' : Value.AnchorHeadEqTuD x n)
    (hview : ∀ k ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      Env.TrackedAtD L Φ k α₀ α → ∃ ℓ' α₀' α' τ₁ τ₂ w₀,
        n = .mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀ ∧ Env.TrackedAtD L Φ k α₀' α')
    (hL : ∀ α₀, x.HardLoanAt [] α₀ → n.HardLoanAt [] α₀)
    (hC : Env.ChainSubTuD Ω (Ω.update i out))
    (hS : ∀ α₀, x.SoftNode α₀ → n.SoftNode α₀ := by intro _ h; simp [Value.SoftNode] at h) :
    Env.P3D D L Φ (Ω.update i out) := by
  refine h.update_tuD hget (fun k S ℓ α₀ α τ_p_0 τ_p w hm htr hcr => ?_)
    (fun k P α₀ hl hn => ?_) hC (fun k P α₀ hs hn => ?_)
  · obtain ⟨hcr₀, hcase⟩ := Value.CrossableD.write_back_same_tuD hw hr hH hA hH' hA' hcr hm
    rcases hcase with ⟨rfl, rfl, hrn⟩ | ⟨w₀, hm₀⟩
    · obtain ⟨ℓ', α₀', α', τ₁, τ₂, w₀, rfl, htr'⟩ := hview k ℓ α₀ α τ_p_0 τ_p w rfl htr
      exact ⟨W, ℓ', α₀', α', τ₁, τ₂, w₀, hrn, htr', hcr₀⟩
    · exact ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hm₀, htr, hcr₀⟩
  · obtain ⟨hl₀, hlift⟩ := Value.HardLoanAt.write_back_same_tuD hw hr hH hA hH' hA' (hL α₀) hl
    exact .inr ⟨P, α₀, hl₀, hn, hlift⟩
  · obtain ⟨hl₀, hlift⟩ :=
      Value.LandSubjectAt.write_back_same_tuD hw hr hH hA hH' hA' (hL α₀) (hS α₀) (.inr hs)
    exact .inr ⟨P, α₀, hl₀, hn, hlift⟩

/-- A crossing walk at a node no folded spine leaves does not leave it (its type-only steps keep
    the node). -/
theorem Value.StructAtD.nil_of_noSpine_tuD {x : Value}
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) {v : Value} {τ u : BC.Ty} {P : PathElems}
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
      exact absurd trivial (hxS .ifThenElse [])
  | vIte =>
      subst hv
      exact absurd trivial (hxS .ifThenElse [])
  | vLoan _ hsp =>
      subst hv
      exact absurd (hsp rfl) (hxS .loan [])
  | box =>
      subst hv
      exact absurd trivial (hxS .deref [])
  | mutBorrow =>
      subst hv
      exact absurd trivial (hxS .deref [])
  | tuple hw =>
      subst hv
      exact absurd ⟨_, hw, trivial⟩ (hxS (.field _) [])
  | cons hw =>
      subst hv
      exact absurd ⟨_, hw, trivial⟩ (hxS (.field _) [])
  | variants hltV hnV hw =>
      subst hv
      exact absurd ⟨_, hw, trivial⟩ (hxS (.field _) [])
  | vField hltV hw =>
      subst hv
      exact absurd ⟨_, hw, trivial⟩ (hxS (.field _) [])
  | adt _ hw =>
      subst hv
      exact absurd ⟨_, hw, trivial⟩ (hxS (.field _) [])

/-- No crossing walk passes a node no folded spine passes (the crossing walk passes only the loan
    nodes folded spines pass). -/
theorem Value.StructAtD.not_of_noSpine_tuD {x : Value}
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) {τ u : BC.Ty} {e : PathElem}
    {Y : PathElems} : ¬ Value.StructAtD D false x τ (e :: Y) u := fun h =>
  List.cons_ne_nil e Y (Value.StructAtD.nil_of_noSpine_tuD hxS h rfl)

/-- **P3D across an environment write of a node no folded spine passes and which is not a
    loan** (round m178A: at the empty tracked family, as `Env.P3D.envWrite_deadEnd_tuD`). -/
theorem Env.P3D.envWrite_noSpine_tuD {Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.P3D D (fun _ => ∅) Φ Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hC : Env.ChainSubTuD Ω Ω')
    (hxs : ∀ α, ¬ x.SoftNode α := by intro _ h; simp [Value.SoftNode] at h) :
    Env.P3D D (fun _ => ∅) Φ Ω' :=
  h.envWrite_deadEnd_tuD hw hxS hxL hC hxs

/-- A node that is not a mutable or virtual mutable loan is no loan. -/
theorem Value.not_loanAt_tuD {x : Value}
    (h₁ : ∀ vis ℓ α₀ α τ_f τs, x ≠ .mutLoan vis ℓ α₀ α τ_f τs)
    (h₂ : ∀ α₀ α v τ_f τs, x ≠ .virtualMutLoan α₀ α v τ_f τs) : ∀ α, ¬ x.LoanAt [] α := by
  rintro α (⟨vis, ℓ, a, τ_f, τs, hr⟩ | ⟨a, v, τ_f, τs, hr⟩)
  · exact h₁ _ _ _ _ _ _ (Read.det hr (.base rfl rfl)).symm
  · exact h₂ _ _ _ _ _ (Read.det hr (.base rfl rfl)).symm

/-- Proof-only: `x` is no typing anchor's node. -/
theorem Value.AnchorHeadEqTuD.of_not_tuD {n x : Value}
    (h₁ : ∀ T k αs θ₀ τs vs ηs ζ φ, n ≠ .adt T k false (some (αs, θ₀)) τs vs ηs ζ φ)
    (h₂ : ∀ α τ_p β τ_f c, n ≠ .activatedResBorrow α τ_p β τ_f c)
    (h₃ : ∀ α τ_p τ_c β τ_f c, n ≠ .activatedResLoan α τ_p τ_c β τ_f c) :
    Value.AnchorHeadEqTuD n x :=
  ⟨fun _ _ _ _ _ _ _ _ _ he => absurd he (h₁ _ _ _ _ _ _ _ _ _),
    fun _ _ _ _ _ he => absurd he (h₂ _ _ _ _ _),
    fun _ _ _ _ _ _ he => absurd he (h₃ _ _ _ _ _ _)⟩

/-- Proof-only: a node of none of the walk's value shapes has the walk head of any node with
    its children and folded-spine steps. -/
theorem Value.WalkHeadEqTuD.of_not_tuD {n x : Value} (hc : ∀ e, x.childAt e = n.childAt e)
    (hs : ∀ e, n.FoldedSpineAlong [e] → x.FoldedSpineAlong [e])
    (h₁ : ∀ s b w a t, n ≠ .ifThenElse s b w a t) (h₂ : ∀ w, n ≠ .box w)
    (h₃ : ∀ ℓ α₀ α τ0 τ w, n ≠ .mutBorrow ℓ α₀ α τ0 τ w) (h₄ : ∀ ws, n ≠ .tuple ws)
    (h₅ : ∀ T k c h τs vs ηs ζ φ, n ≠ .adt T k c h τs vs ηs ζ φ) (h₆ : ¬ n.IsLiveRes)
    (h₇ : ¬ x.IsLiveRes) (h₈ : x.HoldsLiveRes → n.HoldsLiveRes)
    (h₉ : ∀ T k τs vs V, n ≠ .variants T k τs vs V := by intro _ _ _ _ _ h; cases h) :
    Value.WalkHeadEqTuD n x :=
  ⟨hc, hs, fun _ _ _ _ _ he => absurd he (h₁ _ _ _ _ _), fun _ he => absurd he (h₂ _),
    fun _ _ _ _ _ _ he => absurd he (h₃ _ _ _ _ _ _), fun _ he => absurd he (h₄ _),
    fun _ _ _ _ _ _ _ _ _ he => absurd he (h₅ _ _ _ _ _ _ _ _ _), fun _ => h₇,
    fun _ _ _ _ _ _ _ _ _ _ he => absurd (he ▸ trivial) h₆, h₈,
    fun _ _ _ _ _ he => absurd he (h₉ _ _ _ _ _)⟩

/-- **P3D across a same-shape rewrite at an environment path** (both ways same-shape): the
    environment form of `Env.P3D.update_same_tuD`. -/
theorem Env.P3D.envWrite_same_tuD {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {n x : Value} (h : Env.P3D D L Φ Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π x Ω')
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadEqTuD n x)
    (hH' : Value.WalkHeadEqTuD x n) (hA' : Value.AnchorHeadEqTuD x n)
    (hview : ∀ k ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      Env.TrackedAtD L Φ k α₀ α → ∃ ℓ' α₀' α' τ₁ τ₂ w₀,
        n = .mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀ ∧ Env.TrackedAtD L Φ k α₀' α')
    (hL : ∀ α₀, x.HardLoanAt [] α₀ → n.HardLoanAt [] α₀)
    (hC : Env.ChainSubTuD Ω Ω')
    (hS : ∀ α₀, x.SoftNode α₀ → n.SoftNode α₀ := by intro _ h; simp [Value.SoftNode] at h) :
    Env.P3D D L Φ Ω' := by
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
  exact h.update_same_tuD hget hwr hrd hH hA hH' hA' hview hL hC hS

/-- Proof-only: `y` is inert for the deep crossability: no walk value shape, no anchor node, no
    loan, no live reservation (F6″). -/
def Value.InertTuD (y : Value) : Prop :=
  (∀ s b w a t, y ≠ .ifThenElse s b w a t) ∧ (∀ w, y ≠ .box w) ∧
  (∀ ℓ α₀ α τ0 τ w, y ≠ .mutBorrow ℓ α₀ α τ0 τ w) ∧ (∀ ws, y ≠ .tuple ws) ∧
  (∀ T k c h τs vs ηs ζ φ, y ≠ .adt T k c h τs vs ηs ζ φ) ∧
  (∀ α τ_p β τ_f c, y ≠ .activatedResBorrow α τ_p β τ_f c) ∧
  (∀ α τ_p τ_c β τ_f c, y ≠ .activatedResLoan α τ_p τ_c β τ_f c) ∧ (∀ α, ¬ y.LoanAt [] α) ∧
  ¬ y.IsLiveRes ∧ ∀ T k τs vs V, y ≠ .variants T k τs vs V

/-- Shared loans are inert. -/
theorem Value.inert_shrLoan_tuD {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value} :
    (Value.shrLoan vis ℓ α v).InertTuD :=
  ⟨(fun _ _ _ _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
    (fun _ h => by cases h), (fun _ _ _ _ _ _ _ _ _ h => by cases h),
    (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
    Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h),
    fun h => h, fun _ _ _ _ _ h => by cases h⟩

/-- Fake mutable loans are inert. -/
theorem Value.inert_fakeMutLoan_tuD {α : Option Lifetime} {v : Value} :
    (Value.fakeMutLoan α v).InertTuD :=
  ⟨(fun _ _ _ _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
    (fun _ h => by cases h), (fun _ _ _ _ _ _ _ _ _ h => by cases h),
    (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
    Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h),
    fun h => h, fun _ _ _ _ _ h => by cases h⟩

/-- Reserved loans that are not live reservations are inert. -/
theorem Value.inert_resLoan_tuD {vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).InertTuD :=
  ⟨(fun _ _ _ _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
    (fun _ h => by cases h), (fun _ _ _ _ _ _ _ _ _ h => by cases h),
    (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
    Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h),
    fun h => h, fun _ _ _ _ _ h => by cases h⟩

/-- Cyclic reserved loans are inert. -/
theorem Value.inert_cyclicResLoan_tuD {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).InertTuD :=
  ⟨(fun _ _ _ _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
    (fun _ h => by cases h), (fun _ _ _ _ _ _ _ _ _ h => by cases h),
    (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
    Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h),
    fun h => h, fun _ _ _ _ _ h => by cases h⟩

/-- **P3D across a same-shape rewrite of an inert node.** -/
theorem Env.P3D.envWrite_inert_tuD {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {n x : Value} (h : Env.P3D D L Φ Ω) (hr : EnvRead Ω π n) (hw : EnvWrite Ω π x Ω')
    (hc : ∀ e, x.childAt e = n.childAt e)
    (hs : ∀ e, n.FoldedSpineAlong [e] ↔ x.FoldedSpineAlong [e]) (hn : n.InertTuD)
    (hx : x.InertTuD) (hC : Env.ChainSubTuD Ω Ω')
    (hhold : x.HoldsLiveRes ↔ n.HoldsLiveRes := by exact Iff.rfl)
    (hS : ∀ α₀, x.SoftNode α₀ → n.SoftNode α₀ := by intro _ h; simp [Value.SoftNode] at h) :
    Env.P3D D L Φ Ω' := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆, n₇, -, n₉, n₁₀⟩ := hn
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, x₈, x₉, x₁₀⟩ := hx
  exact h.envWrite_same_tuD hr hw
    (Value.WalkHeadEqTuD.of_not_tuD hc (fun e he => (hs e).mp he) n₁ n₂ n₃ n₄ n₅ n₉ x₉ hhold.mp
      n₁₀)
    (Value.AnchorHeadEqTuD.of_not_tuD (fun T k αs θ₀ => n₅ T k false (some (αs, θ₀))) n₆ n₇)
    (Value.WalkHeadEqTuD.of_not_tuD (fun e => (hc e).symm) (fun e he => (hs e).mpr he)
      x₁ x₂ x₃ x₄ x₅ x₉ n₉ hhold.mpr x₁₀)
    (Value.AnchorHeadEqTuD.of_not_tuD (fun T k αs θ₀ => x₅ T k false (some (αs, θ₀))) x₆ x₇)
    (fun _ _ _ _ _ _ _ he => absurd he (x₃ _ _ _ _ _ _))
    (fun α hl => absurd hl (Value.not_hardLoanAt_tuD x₈ x₉ α)) hC hS

/-- A node no folded spine passes: its children are not entered by a spine step. -/
theorem Value.noSpine_tuD {x : Value}
    (h : ∀ e c, x.childAt e = some c → ¬ x.FoldedSpineAlong [e]) :
    ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y) := by
  intro e Y hs
  obtain ⟨h₁, c, hc, -⟩ := Value.foldedSpineAlong_cons_iff.mp hs
  exact h e c hc h₁

/-- **P3D across the write of a node no folded spine step leaves, which is not a loan** (the kill,
    keep and cyclic steps of the End phase; round m178A: at the empty tracked family). -/
theorem Env.P3D.envWrite_kill_tuD {Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.P3D D (fun _ => ∅) Φ Ω) (hw : EnvWrite Ω π x Ω')
    (hS : ∀ e, ¬ x.FoldedSpineAlong [e])
    (h₁ : ∀ vis ℓ α₀ α τ_f τs, x ≠ .mutLoan vis ℓ α₀ α τ_f τs)
    (h₂ : ∀ α₀ α v τ_f τs, x ≠ .virtualMutLoan α₀ α v τ_f τs)
    (hC : Env.ChainSubTuD Ω Ω')
    (hxs : ∀ α, ¬ x.SoftNode α := by intro _ h; simp [Value.SoftNode] at h) :
    Env.P3D D (fun _ => ∅) Φ Ω' :=
  h.envWrite_noSpine_tuD hw (Value.noSpine_tuD fun e _ _ => hS e) (Value.not_loanAt_tuD h₁ h₂) hC
    hxs

/-- Mutable borrows of the same content have the same walk head. -/
theorem Value.walkHeadEq_mutBorrow_tuD {ℓ ℓ' : LoanId} {α₀ α₀' : Lifetime}
    {α α' : Option Lifetime} {τ0 τ τ0' τ' : BC.Ty} {w : Value} :
    Value.WalkHeadEqTuD (.mutBorrow ℓ α₀ α τ0 τ w) (.mutBorrow ℓ' α₀' α' τ0' τ' w) :=
  ⟨PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl,
    fun e he => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
        simp [Value.FoldedSpineAlong] at he ⊢,
    (fun _ _ _ _ _ he => by cases he), (fun _ he => by cases he),
    (fun _ _ _ _ _ _ he => by cases he; exact ⟨_, _, _, _, _, rfl⟩), (fun _ he => by cases he),
    (fun _ _ _ _ _ _ _ _ _ he => by cases he), (fun _ h => h),
    (fun _ _ _ _ _ _ _ _ _ _ he => by cases he), fun h => h, fun _ _ _ _ _ he => by cases he⟩

/-- Mutable borrows are no anchor nodes. -/
theorem Value.anchorHeadEq_mutBorrow_tuD {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ0 τ : BC.Ty} {w x : Value} : Value.AnchorHeadEqTuD (.mutBorrow ℓ α₀ α τ0 τ w) x :=
  Value.AnchorHeadEqTuD.of_not_tuD (fun _ _ _ _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he)

/-- Activated reserved borrows of the same content and future type have the same shape. -/
theorem Value.headEq_activatedResBorrow_tuD {α α' β β' : Option Lifetime} {τ_p τ_f : BC.Ty}
    {v_b : Value} :
    Value.WalkHeadEqTuD (.activatedResBorrow α τ_p β τ_f v_b)
      (.activatedResBorrow α' τ_p β' τ_f v_b) ∧
    Value.AnchorHeadEqTuD (.activatedResBorrow α τ_p β τ_f v_b)
      (.activatedResBorrow α' τ_p β' τ_f v_b) :=
  ⟨Value.WalkHeadEqTuD.of_not_tuD (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (fun e he => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at he ⊢)
      (fun _ _ _ _ _ he => by cases he) (fun _ he => by cases he)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ _ he => by cases he) (fun h => h) (fun h => h) (fun h => h),
    (fun _ _ _ _ _ _ _ _ _ he => by cases he),
    (fun _ _ _ _ _ he => by cases he; exact ⟨_, _, rfl⟩),
    (fun _ _ _ _ _ _ he => by cases he)⟩

/-- Activated reserved loans of the same content and future type have the same shape. -/
theorem Value.headEq_activatedResLoan_tuD {α α' β β' : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {v_l : Value} :
    Value.WalkHeadEqTuD (.activatedResLoan α τ_p τ_c β τ_f v_l)
      (.activatedResLoan α' τ_p τ_c β' τ_f v_l) ∧
    Value.AnchorHeadEqTuD (.activatedResLoan α τ_p τ_c β τ_f v_l)
      (.activatedResLoan α' τ_p τ_c β' τ_f v_l) :=
  ⟨Value.WalkHeadEqTuD.of_not_tuD (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (fun e he => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at he ⊢)
      (fun _ _ _ _ _ he => by cases he) (fun _ he => by cases he)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ _ he => by cases he) (fun h => h) (fun h => h) (fun h => h),
    (fun _ _ _ _ _ _ _ _ _ he => by cases he), (fun _ _ _ _ _ he => by cases he),
    (fun _ _ _ _ _ _ he => by cases he; exact ⟨_, _, _, _, rfl⟩)⟩

/-- Reserved loans differing in their view only have the same shape both ways, and keep their
    hard-loan lifetimes (the metadata reset ReorgEnd-ReservedLoan-Keep). -/
theorem Value.headEq_resLoan_tuD {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α α' β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    Value.WalkHeadEqTuD (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
      (.resLoan res ℓ α₀ α' τ_p v_c vis β₀ β τ_f τs) ∧
    Value.AnchorHeadEqTuD (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
      (.resLoan res ℓ α₀ α' τ_p v_c vis β₀ β τ_f τs) ∧
    (∀ a, (Value.resLoan res ℓ α₀ α' τ_p v_c vis β₀ β τ_f τs).HardLoanAt [] a →
      (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).HardLoanAt [] a) ∧
    ∀ a, (Value.resLoan res ℓ α₀ α' τ_p v_c vis β₀ β τ_f τs).SoftNode a →
      (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).SoftNode a := by
  refine ⟨⟨PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl, fun e he => ?_,
    (fun _ _ _ _ _ he => by cases he), (fun _ he => by cases he),
    (fun _ _ _ _ _ _ he => by cases he), (fun _ he => by cases he),
    (fun _ _ _ _ _ _ _ _ _ he => by cases he), fun h => ?_,
    (fun _ _ _ _ _ _ _ _ _ _ he => by cases he; exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩),
    fun h => by
      cases res with
      | true => trivial
      | false => exact h,
    fun _ _ _ _ _ he => by cases he⟩,
    Value.AnchorHeadEqTuD.of_not_tuD (fun _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ he => by cases he), ?_, ?_⟩
  · cases res with
    | false =>
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at he ⊢
    | true =>
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at he ⊢
  · cases res with
    | true => exact absurd trivial h
    | false => exact fun h' => h'
  · rintro a (hl | ⟨ℓ', a₀, a', τp, w, vis', b₀, b, τf, τs', hn, ha⟩)
    · exact absurd hl (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ he => by cases he) a)
    · cases Read.det hn (.base rfl rfl)
      exact .inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, .base rfl rfl, ha⟩
  · intro a h
    cases res with
    | false => exact h
    | true => exact h

end BorrowCheck.LLBCA

end

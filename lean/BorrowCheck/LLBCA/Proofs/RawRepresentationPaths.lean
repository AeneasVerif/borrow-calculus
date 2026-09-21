module

public import BorrowCheck.LLBCA.Proofs.RawRepresentation

@[expose] public section

namespace BorrowCheck.LLBCA

theorem RawCyclicRepr.invert {D : BC.DeclCtx} {v w : Value}
    (h : RawCyclicRepr D v w) :
    match v with
    | .lit l => w = .lit l
    | .var a u => ∃ u', w = .var a u' ∧ RawCyclicRepr D u u'
    | .tuple vs => ∃ ws, w = .tuple ws ∧ RawCyclicReprList D vs ws
    | .box u => ∃ u', w = .box u' ∧ RawCyclicRepr D u u'
    | .mutLoan vis ℓ α₀ α τ _ =>
        ∃ τ' ts', w = .mutLoan vis ℓ α₀ α τ' ts' ∧ BC.Compat D τ τ' ∧
          ∀ t ∈ ts', BC.Compat D τ' t
    | .mutBorrow ℓ α₀ α τ u =>
        ∃ τ' u', w = .mutBorrow ℓ α₀ α τ' u' ∧
          BC.Compat D τ τ' ∧ RawCyclicRepr D u u'
    | .deadMutBorrow α tp tc u =>
        ∃ tp' tc' u', w = .deadMutBorrow α tp' tc' u' ∧
          BC.Compat D tp tp' ∧ BC.Compat D tc tc' ∧ RawCyclicReprOpt D u u'
    | .cyclicMutLoan vis ℓ α τ _ =>
        ∃ τ' ts', w = .cyclicMutLoan vis ℓ α τ' ts' ∧ BC.Compat D τ τ' ∧
          ∀ t ∈ ts', BC.Compat D τ' t
    | .cyclicMutBorrow ℓ α tp tc u =>
        ∃ tp' tc' u', w = .cyclicMutBorrow ℓ α tp' tc' u' ∧
          BC.Compat D tp tp' ∧ BC.Compat D tc tc' ∧ RawCyclicRepr D u u'
    | .virtualMutLoan α₀ α u τ _ =>
        ∃ u' τ' ts', w = .virtualMutLoan α₀ α u' τ' ts' ∧
          RawCyclicRepr D u u' ∧ BC.Compat D τ τ' ∧
          ∀ t ∈ ts', BC.Compat D τ' t
    | .fakeMutLoan α u => ∃ u', w = .fakeMutLoan α u' ∧ RawCyclicRepr D u u'
    | .shrLoan vis ℓ α u => ∃ u', w = .shrLoan vis ℓ α u' ∧ RawCyclicRepr D u u'
    | .shrBorrow ℓ P α₀ τ₀ α τ =>
        ∃ τ'₀ τ', w = .shrBorrow ℓ P α₀ τ'₀ α τ' ∧
          BC.Compat D τ₀ τ'₀ ∧ BC.Compat D τ τ'
    | .deadShrBorrow α τ u =>
        ∃ τ' u', w = .deadShrBorrow α τ' u' ∧ BC.Compat D τ τ' ∧ RawCyclicReprOpt D u u'
    | .adt T n _ αs ts vs =>
        ∃ cons' ts' ws, w = .adt T n cons' αs ts' ws ∧
          (∃ hlen : ts.length = ts'.length,
            ∀ i (hi : i < ts.length), BC.Compat D ts[i] ts'[i]) ∧ RawCyclicReprList D vs ws
    | .bot u τ =>
        ∃ u' τ', w = .bot u' τ' ∧ BC.Compat D τ τ' ∧ RawCyclicReprOpt D u u' := by
  cases h with
  | lit hv hw => subst v; exact hw
  | var hv hr hw => subst v; exact ⟨_, hw, hr⟩
  | tuple hv hr hw => subst v; exact ⟨_, hw, hr⟩
  | box hv hr hw => subst v; exact ⟨_, hw, hr⟩
  | mutLoan hv hc ht hw => subst v; exact ⟨_, _, hw, hc, ht⟩
  | mutBorrow hv hc hr hw => subst v; exact ⟨_, _, hw, hc, hr⟩
  | deadMutBorrow hv hp hc hr hw => subst v; exact ⟨_, _, _, hw, hp, hc, hr⟩
  | cyclicMutLoan hv hc ht hw => subst v; exact ⟨_, _, hw, hc, ht⟩
  | cyclicMutBorrow hv hp hc hr hw => subst v; exact ⟨_, _, _, hw, hp, hc, hr⟩
  | virtualMutLoan hv hr hc ht hw => subst v; exact ⟨_, _, _, hw, hr, hc, ht⟩
  | fakeMutLoan hv hr hw => subst v; exact ⟨_, hw, hr⟩
  | shrLoan hv hr hw => subst v; exact ⟨_, hw, hr⟩
  | shrBorrow hv h₀ hc hw => subst v; exact ⟨_, _, hw, h₀, hc⟩
  | deadShrBorrow hv hc hr hw => subst v; exact ⟨_, _, hw, hc, hr⟩
  | adt hv hl ht hr hw => subst v; exact ⟨_, _, _, hw, ⟨hl, ht⟩, hr⟩
  | bot hv hc hr hw => subst v; exact ⟨_, _, hw, hc, hr⟩

theorem RawCyclicRepr.invert_back {D : BC.DeclCtx} {v w : Value}
    (h : RawCyclicRepr D v w) :
    match w with
    | .lit l => v = .lit l
    | .var a u' => ∃ u, v = .var a u ∧ RawCyclicRepr D u u'
    | .tuple ws => ∃ vs, v = .tuple vs ∧ RawCyclicReprList D vs ws
    | .box u' => ∃ u, v = .box u ∧ RawCyclicRepr D u u'
    | .mutLoan vis ℓ α₀ α τ' _ =>
        ∃ τ ts, v = .mutLoan vis ℓ α₀ α τ ts ∧ BC.Compat D τ τ'
    | .mutBorrow ℓ α₀ α τ' u' =>
        ∃ τ u, v = .mutBorrow ℓ α₀ α τ u ∧ BC.Compat D τ τ' ∧ RawCyclicRepr D u u'
    | .deadMutBorrow α tp' tc' u' =>
        ∃ tp tc u, v = .deadMutBorrow α tp tc u ∧
          BC.Compat D tp tp' ∧ BC.Compat D tc tc' ∧ RawCyclicReprOpt D u u'
    | .cyclicMutLoan vis ℓ α τ' _ =>
        ∃ τ ts, v = .cyclicMutLoan vis ℓ α τ ts ∧ BC.Compat D τ τ'
    | .cyclicMutBorrow ℓ α tp' tc' u' =>
        ∃ tp tc u, v = .cyclicMutBorrow ℓ α tp tc u ∧
          BC.Compat D tp tp' ∧ BC.Compat D tc tc' ∧ RawCyclicRepr D u u'
    | .virtualMutLoan α₀ α u' τ' _ =>
        ∃ u τ ts, v = .virtualMutLoan α₀ α u τ ts ∧
          RawCyclicRepr D u u' ∧ BC.Compat D τ τ'
    | .fakeMutLoan α u' => ∃ u, v = .fakeMutLoan α u ∧ RawCyclicRepr D u u'
    | .shrLoan vis ℓ α u' => ∃ u, v = .shrLoan vis ℓ α u ∧ RawCyclicRepr D u u'
    | .shrBorrow ℓ P α₀ τ'₀ α τ' =>
        ∃ τ₀ τ, v = .shrBorrow ℓ P α₀ τ₀ α τ ∧
          BC.Compat D τ₀ τ'₀ ∧ BC.Compat D τ τ'
    | .deadShrBorrow α τ' u' =>
        ∃ τ u, v = .deadShrBorrow α τ u ∧ BC.Compat D τ τ' ∧ RawCyclicReprOpt D u u'
    | .adt T n _ αs ts' ws =>
        ∃ cons ts vs, v = .adt T n cons αs ts vs ∧
          (∃ hlen : ts.length = ts'.length,
            ∀ i (hi : i < ts.length), BC.Compat D ts[i] ts'[i]) ∧ RawCyclicReprList D vs ws
    | .bot u' τ' =>
        ∃ u τ, v = .bot u τ ∧ BC.Compat D τ τ' ∧ RawCyclicReprOpt D u u' := by
  cases h with
  | lit hv hw => subst w; exact hv
  | var hv hr hw => subst w; exact ⟨_, hv, hr⟩
  | tuple hv hr hw => subst w; exact ⟨_, hv, hr⟩
  | box hv hr hw => subst w; exact ⟨_, hv, hr⟩
  | mutLoan hv hc ht hw => subst w; exact ⟨_, _, hv, hc⟩
  | mutBorrow hv hc hr hw => subst w; exact ⟨_, _, hv, hc, hr⟩
  | deadMutBorrow hv hp hc hr hw => subst w; exact ⟨_, _, _, hv, hp, hc, hr⟩
  | cyclicMutLoan hv hc ht hw => subst w; exact ⟨_, _, hv, hc⟩
  | cyclicMutBorrow hv hp hc hr hw => subst w; exact ⟨_, _, _, hv, hp, hc, hr⟩
  | virtualMutLoan hv hr hc ht hw => subst w; exact ⟨_, _, _, hv, hr, hc⟩
  | fakeMutLoan hv hr hw => subst w; exact ⟨_, hv, hr⟩
  | shrLoan hv hr hw => subst w; exact ⟨_, hv, hr⟩
  | shrBorrow hv h₀ hc hw => subst w; exact ⟨_, _, hv, h₀, hc⟩
  | deadShrBorrow hv hc hr hw => subst w; exact ⟨_, _, hv, hc, hr⟩
  | adt hv hl ht hr hw => subst w; exact ⟨_, _, _, hv, ⟨hl, ht⟩, hr⟩
  | bot hv hc hr hw => subst w; exact ⟨_, _, hv, hc, hr⟩

theorem RawCyclicReprList.getElem? {D : BC.DeclCtx} {vs ws : List Value}
    (h : RawCyclicReprList D vs ws) (i : Nat) :
    Option.Rel (RawCyclicRepr D) vs[i]? ws[i]? := by
  have hr := h.forall₂
  clear h
  induction hr generalizing i with
  | nil => exact .none
  | cons hh ht ih =>
      cases i with
      | zero => exact .some hh
      | succ i => exact ih i

theorem RawCyclicRepr.ids {D : BC.DeclCtx} {v w : Value}
    (h : RawCyclicRepr D v w) :
    v.loanId = w.loanId ∧ v.mutBorrowId = w.mutBorrowId := by
  cases h with
  | lit hv hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | var hv hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | tuple hv hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | box hv hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | mutLoan hv hc ht hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | mutBorrow hv hc hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | deadMutBorrow hv hp hc hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | cyclicMutLoan hv hc ht hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | cyclicMutBorrow hv hp hc hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | virtualMutLoan hv hr hc ht hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | fakeMutLoan hv hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | shrLoan hv hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | shrBorrow hv h₀ hc hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | deadShrBorrow hv hc hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | adt hv hl ht hr hw => subst v; subst w; exact ⟨rfl, rfl⟩
  | bot hv hc hr hw => subst v; subst w; exact ⟨rfl, rfl⟩

theorem RawCyclicRepr.childAt {D : BC.DeclCtx} {v w : Value}
    (h : RawCyclicRepr D v w) (e : PathElem) :
    Option.Rel (RawCyclicRepr D) (v.childAt e) (w.childAt e) := by
  cases h with
  | lit hv hw =>
      subst v; subst w
      cases e with
      | var | deref | loan | cycle | bot | field i => exact .none
  | var hv hr hw =>
      subst v; subst w
      cases e with
      | var => exact .some hr
      | deref | loan | cycle | bot | field i => exact .none
  | tuple hv hr hw =>
      subst v; subst w
      cases e with
      | field i => exact hr.getElem? i
      | var | deref | loan | cycle | bot => exact .none
  | box hv hr hw =>
      subst v; subst w
      cases e with
      | deref => exact .some hr
      | var | loan | cycle | bot | field i => exact .none
  | mutLoan hv hc ht hw =>
      subst v; subst w
      cases e with
      | var | deref | loan | cycle | bot | field i => exact .none
  | mutBorrow hv hc hr hw =>
      subst v; subst w
      cases e with
      | deref => exact .some hr
      | var | loan | cycle | bot | field i => exact .none
  | deadMutBorrow hv hp hc hr hw =>
      subst v; subst w
      cases hr with
      | none hv hw =>
          subst_vars
          cases e with
          | var | deref | loan | cycle | bot | field i => exact .none
      | some hv hr hw =>
          subst_vars
          cases e with
          | bot => exact .some hr
          | var | deref | loan | cycle | field i => exact .none
  | cyclicMutLoan hv hc ht hw =>
      subst v; subst w
      cases e with
      | var | deref | loan | cycle | bot | field i => exact .none
  | cyclicMutBorrow hv hp hc hr hw =>
      subst v; subst w
      cases e with
      | cycle => exact .some hr
      | var | deref | loan | bot | field i => exact .none
  | virtualMutLoan hv hr hc ht hw =>
      subst v; subst w
      cases e with
      | loan => exact .some hr
      | var | deref | cycle | bot | field i => exact .none
  | fakeMutLoan hv hr hw =>
      subst v; subst w
      cases e with
      | loan => exact .some hr
      | var | deref | cycle | bot | field i => exact .none
  | shrLoan hv hr hw =>
      subst v; subst w
      cases e with
      | loan => exact .some hr
      | var | deref | cycle | bot | field i => exact .none
  | shrBorrow hv h₀ hc hw =>
      subst v; subst w
      cases e with
      | var | deref | loan | cycle | bot | field i => exact .none
  | deadShrBorrow hv hc hr hw =>
      subst v; subst w
      cases hr with
      | none hv hw =>
          subst_vars
          cases e with
          | var | deref | loan | cycle | bot | field i => exact .none
      | some hv hr hw =>
          subst_vars
          cases e with
          | bot => exact .some hr
          | var | deref | loan | cycle | field i => exact .none
  | adt hv hl ht hr hw =>
      subst v; subst w
      cases e with
      | field i => exact hr.getElem? i
      | var | deref | loan | cycle | bot => exact .none
  | bot hv hc hr hw =>
      subst v; subst w
      cases hr with
      | none hv hw =>
          subst_vars
          cases e with
          | var | deref | loan | cycle | bot | field i => exact .none
      | some hv hr hw =>
          subst_vars
          cases e with
          | bot => exact .some hr
          | var | deref | loan | cycle | field i => exact .none

theorem RawCyclicRepr.read {D : BC.DeclCtx} {v w u : Value} {P : PathElems}
    (h : RawCyclicRepr D v w) (hr : Read v P u) :
    ∃ u', Read w P u' ∧ RawCyclicRepr D u u' := by
  induction P generalizing v w with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact ⟨w, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨v₁, hv, hr⟩ := Read.cons_iff.mp hr
      have hc := h.childAt e
      rw [hv] at hc
      cases hw : w.childAt e with
      | none => rw [hw] at hc; cases hc
      | some w₁ =>
          rw [hw] at hc
          cases hc with
          | some hs =>
              obtain ⟨u', hr', hs'⟩ := ih hs hr
              exact ⟨u', Read.cons_iff.mpr ⟨w₁, hw, hr'⟩, hs'⟩

theorem RawCyclicRepr.read_back {D : BC.DeclCtx} {v w u : Value} {P : PathElems}
    (h : RawCyclicRepr D v w) (hr : Read w P u) :
    ∃ u₀, Read v P u₀ ∧ RawCyclicRepr D u₀ u := by
  induction P generalizing v w with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact ⟨v, .base rfl rfl, h⟩
  | cons e P ih =>
      obtain ⟨w₁, hw, hr⟩ := Read.cons_iff.mp hr
      have hc := h.childAt e
      rw [hw] at hc
      cases hv : v.childAt e with
      | none => rw [hv] at hc; cases hc
      | some v₁ =>
          rw [hv] at hc
          cases hc with
          | some hs =>
              obtain ⟨u₀, hr₀, hs₀⟩ := ih hs hr
              exact ⟨u₀, Read.cons_iff.mpr ⟨v₁, hv, hr₀⟩, hs₀⟩

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewSatErase
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AlphaAtWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBounded

@[expose] public section

/-! # `Γ ⊢ Ω ≈_cyclic Ω'` preserves the simulation invariant

A direct enlargement step only rewrites the set `Α_c` stored in both halves of
one cyclic pair. This module transports the predicates the simulation invariant
is made of along environments that are equal up to stored cyclic sets
(`Value.eraseCyclicSets`), and proves that a step whose new members are covered
at the pair's anchor preserves `Env.WellFormedAndLive` and `Env.SimInvariant`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLe LftDead)

/-! ### Inverting erasure on the remaining constructors -/

theorem Value.eq_lit_of_eraseCyclicSets {v : Value} {q : Option (SymbolId × Bool)}
    {l : Literal} (h : v.eraseCyclicSets = .lit q l) : v = .lit q l := by
  match v, h with
  | .lit .., h => simpa only [Value.eraseCyclicSets] using h
  | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ _, h
  | .deadShrBorrow _ _ _, h | .ghost .., h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_fnPtr_of_eraseCyclicSets {v : Value} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : v.eraseCyclicSets = .fnPtr f τs τ_fn τ_fn_0) : v = .fnPtr f τs τ_fn τ_fn_0 := by
  cases v with
  | fnPtr => simpa only [Value.eraseCyclicSets] using h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.eraseCyclicSets] at h
      | some w => simp [Value.eraseCyclicSets] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | ifThenElse | adt | deadMutBorrow
  | deadShrBorrow | ghost => simp [Value.eraseCyclicSets] at h

theorem Value.eq_mutLoan_of_eraseCyclicSets {v : Value} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.eraseCyclicSets = .mutLoan vis ℓ α₀ α τ_f τs) :
    v = .mutLoan vis ℓ α₀ α τ_f τs := by
  match v, h with
  | .mutLoan .., h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ _, h
  | .deadShrBorrow _ _ _, h | .ghost .., h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_resBorrow_of_eraseCyclicSets {v : Value} {res : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (h : v.eraseCyclicSets = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) :
    v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f := by
  match v, h with
  | .resBorrow .., h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ _, h
  | .deadShrBorrow _ _ _, h | .ghost .., h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_deadMutBorrow_of_eraseCyclicSets {v : Value} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime}
    (h : v.eraseCyclicSets = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) :
    v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs := by
  match v, h with
  | .deadMutBorrow _ _ _ _ _ _, h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h
  | .deadShrBorrow _ _ _, h | .ghost .., h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_deadShrBorrow_of_eraseCyclicSets {v : Value} {α : Option Lifetime}
    {τ₀ τ : BC.Value} (h : v.eraseCyclicSets = .deadShrBorrow α τ₀ τ) :
    v = .deadShrBorrow α τ₀ τ := by
  match v, h with
  | .deadShrBorrow _ _ _, h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ _, h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_botNone_of_eraseCyclicSets {v : Value} {τ : BC.Value}
    (h : v.eraseCyclicSets = .bot none τ) : v = .bot none τ := by
  match v, h with
  | .bot none _, h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ _, h
  | .deadShrBorrow _ _ _, h
  | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_botOpt_of_eraseCyclicSets {v : Value} {τ : BC.Value} {c : Option Value}
    (h : v.eraseCyclicSets = (Value.bot c τ).eraseCyclicSets) : ∃ c', v = .bot c' τ := by
  cases c with
  | none => exact ⟨none, Value.eq_botNone_of_eraseCyclicSets h⟩
  | some c =>
      obtain ⟨u, rfl, -⟩ := Value.eq_bot_of_eraseCyclicSets h
      exact ⟨some u, rfl⟩

/-- Lists equal up to erasure have the same length and pointwise equal erasures. -/
theorem Values.eraseCyclicSets_eq_getElem {us vs : List Value}
    (h : Values.eraseCyclicSets us = Values.eraseCyclicSets vs) :
    us.length = vs.length ∧
      ∀ i (hi : i < us.length) (hi' : i < vs.length),
        us[i].eraseCyclicSets = vs[i].eraseCyclicSets := by
  rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at h
  have hlen : us.length = vs.length := by
    simpa using congrArg List.length h
  refine ⟨hlen, fun i hi hi' => ?_⟩
  have := congrArg (fun l => l[i]?) h
  simpa [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi'] using this

theorem Value.toBC_eq_of_eraseCyclicSets {u v : Value}
    (h : u.eraseCyclicSets = v.eraseCyclicSets) : u.toBC = v.toBC := by
  rw [← Value.toBC_eraseCyclicSets u, h, Value.toBC_eraseCyclicSets]

/-! ### Hidden lifetimes ignore stored cyclic sets -/

mutual
/-- Erasing the stored cyclic sets keeps the hidden lifetimes of a value. -/
theorem Value.hiddenAdt_eraseCyclicSets :
    ∀ v : Value, v.eraseCyclicSets.hiddenAdt = v.hiddenAdt
  | .lit .. | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow .. | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.eraseCyclicSets, Value.hiddenAdt]
  | .var _ v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v _ | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .ifThenElse _ _ v _ _ | .ghost v _ => by
      simp only [Value.eraseCyclicSets, Value.hiddenAdt]
      exact Value.hiddenAdt_eraseCyclicSets v
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.hiddenAdt]
      exact Values.hiddenAdt_eraseCyclicSets vs ∅
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.eraseCyclicSets, Value.hiddenAdt]
      rw [Values.hiddenAdt_eraseCyclicSets vs ∅]

/-- `Value.hiddenAdt_eraseCyclicSets`, folded over a list of values. -/
theorem Values.hiddenAdt_eraseCyclicSets :
    ∀ (vs : List Value) (acc : Finset Lifetime),
      (Values.eraseCyclicSets vs).foldl (fun acc v => acc ∪ v.hiddenAdt) acc =
        vs.foldl (fun acc v => acc ∪ v.hiddenAdt) acc
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [Values.eraseCyclicSets, List.foldl_cons]
      rw [Value.hiddenAdt_eraseCyclicSets v]
      exact Values.hiddenAdt_eraseCyclicSets vs _
end

theorem Value.hiddenAdt_eq_of_eraseCyclicSets {u v : Value}
    (h : u.eraseCyclicSets = v.eraseCyclicSets) : u.hiddenAdt = v.hiddenAdt := by
  rw [← Value.hiddenAdt_eraseCyclicSets u, h, Value.hiddenAdt_eraseCyclicSets]

mutual
/-- Erasing the stored cyclic sets keeps the retained lists of a value. -/
theorem Value.retained_eraseCyclicSets :
    ∀ v : Value, v.eraseCyclicSets.retained = v.retained
  | .lit .. | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow .. | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.eraseCyclicSets, Value.retained]
  | .var _ v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v _ | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .ifThenElse _ _ v _ _ | .ghost v _ => by
      simp only [Value.eraseCyclicSets, Value.retained]
      rw [Value.retained_eraseCyclicSets v]
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.retained]
      exact Values.retained_eraseCyclicSets vs 0
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.eraseCyclicSets, Value.retained]
      exact Values.retained_eraseCyclicSets vs 0

/-- `Value.retained_eraseCyclicSets`, folded over a list of values. -/
theorem Values.retained_eraseCyclicSets :
    ∀ (vs : List Value) (acc : Multiset Lifetime),
      (Values.eraseCyclicSets vs).foldl (fun acc v => acc + v.retained) acc =
        vs.foldl (fun acc v => acc + v.retained) acc
  | [], _ => rfl
  | v :: vs, acc => by
      simp only [Values.eraseCyclicSets, List.foldl_cons]
      rw [Value.retained_eraseCyclicSets v]
      exact Values.retained_eraseCyclicSets vs _
end

/-- Values with the same cyclic-set erasure have the same hidden lifetimes (ADT hidden lists
    and retained lists). -/
theorem Value.hiddenOf_eq_of_eraseCyclicSets {u v : Value}
    (h : u.eraseCyclicSets = v.eraseCyclicSets) : u.hiddenOf = v.hiddenOf := by
  have hr : u.retained = v.retained := by
    rw [← Value.retained_eraseCyclicSets u, h, Value.retained_eraseCyclicSets]
  simp only [Value.hiddenOf, Value.hiddenAdt_eq_of_eraseCyclicSets h, hr]

/-! ### Forgettability ignores stored cyclic sets, up to growing the stored sets of the cyclic
    mutable borrows -/

/-- The sets stored in the cyclic mutable borrows of `v'` grow those stored at the same paths
    in `v`. LLBCα forgettability (Forgettable-CyclicMutableBorrow) checks the content of a
    cyclic mutable borrow at its stored set, so it is only preserved when these sets grow. -/
def Value.CmbSetsGrow (v v' : Value) : Prop :=
  ∀ {P : PathElems} {ℓ : LoanId} {A A' : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c c' : Value},
    Read v P (.cyclicMutBorrow ℓ A β τ_p_0 τ_p τ_c_0 τ_c c) →
    Read v' P (.cyclicMutBorrow ℓ A' β τ_p_0 τ_p τ_c_0 τ_c c') → A ⊆ A'

theorem Value.CmbSetsGrow.child {v v' c c' : Value} {e : PathElem} (h : v.CmbSetsGrow v')
    (hc : v.childAt e = some c) (hc' : v'.childAt e = some c') : c.CmbSetsGrow c' :=
  fun hr hr' => h (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c', hc', hr'⟩)

private theorem Forgettable.of_eraseCyclicSets_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : ForgettableU D Δ Γ μ Α Y U inside v) :
    ∀ (v' : Value), v'.eraseCyclicSets = v.eraseCyclicSets → v.CmbSetsGrow v' →
      ForgettableU D Δ Γ μ Α Y U inside v' := by
  apply ForgettableU.rec (t := h)
    (motive := fun Γ μ Α Y U inside v _ =>
      ∀ (v' : Value), v'.eraseCyclicSets = v.eraseCyclicSets → v.CmbSetsGrow v' →
        ForgettableU D Δ Γ μ Α Y U inside v')
  case fnPtr =>
      intro Γ μ Α Y U inside v f τs τ_fn τ_fn_0 hv v' he hg
      subst hv
      exact .fnPtr (Value.eq_fnPtr_of_eraseCyclicSets he)
  case ifThenElse =>
      intro Γ μ Α Y U inside source v s b τ_i_0 τ hv hf hτ ih v' he hg
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      exact .ifThenElse rfl (ih _ hu (hg.child (e := .ifThenElse) rfl rfl)) hτ
  case ghost =>
      intro Γ μ Α Y U inside v v₀ ηs hv hc ih v' he hg
      subst hv
      obtain ⟨u, rfl, hu⟩ :=
        Value.eq_ghost_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
      exact .ghost rfl (ih _ hu (hg.child (e := .loan) rfl rfl))
  case var =>
      intro Γ μ Α Y U inside v v_inner name hv hf v' he hg
      subst hv
      obtain ⟨u, rfl, -⟩ := Value.eq_var_of_eraseCyclicSets he
      exact .var rfl hf
  case lit =>
      intro Γ μ Α Y U inside v q l hv v' he hg
      subst hv
      exact .lit (Value.eq_lit_of_eraseCyclicSets he)
  case deadMutBorrow =>
      intro Γ μ Α Y U inside v β τ_p_0 τ_p τ_c_0 τ_c ηs hv hnf v' he hg
      subst hv
      obtain rfl := Value.eq_deadMutBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using he)
      exact .deadMutBorrow rfl hnf
  case mutLoan =>
      intro Γ μ Α Y U inside v vis ℓ β₀ β τ_f τs hv hf v' he hg
      subst hv
      exact .mutLoan (Value.eq_mutLoan_of_eraseCyclicSets he) hf
  case cyclicMutLoan =>
      intro Γ μ Α Y U inside v vis ℓ Α_c β τ_f τs hv hf v' he hg
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he
      exact .cyclicMutLoan rfl hf
  case cyclicMutBorrow =>
      intro Γ μ Α Y U inside v v_c ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c Y₁ hv hY hcs hs hin ih v' he hg
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
      have hu : u.eraseCyclicSets = v_c.eraseCyclicSets := by
        simpa only [Value.eraseCyclicSets, Value.cyclicMutBorrow.injEq, true_and] using he
      refine .cyclicMutBorrow rfl hY hcs hs ?_
      rw [Value.hiddenOf_eq_of_eraseCyclicSets hu]
      exact (ih _ hu (hg.child (e := .cycle) rfl rfl)).mono_alpha
        (hg (Read.base rfl rfl) (Read.base rfl rfl))
  case virtualMutLoan =>
      intro Γ μ Α Y U inside v v_inner β₀ β τ_f τs hv hf hc ih v' he hg
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoan rfl hf (ih _ hu (hg.child (e := .loan) rfl rfl))
  case fakeMutLoan =>
      intro Γ μ Α Y U inside v v_inner β hv hd hc ih v' he hg
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoan rfl hd (ih _ hu (hg.child (e := .loan) rfl rfl))
  case shrLoan =>
      intro Γ μ Α Y U inside v v_inner vis ℓ β hv hcond hc ih v' he hg
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      exact .shrLoan rfl hcond (ih _ hu (hg.child (e := .loan) rfl rfl))
  case shrBorrow =>
      intro Γ μ Α Y U inside v ℓ β₀ τ₀ β τ hv v' he hg
      subst hv
      exact .shrBorrow (Value.eq_shrBorrow_of_eraseCyclicSets he)
  case deadShrBorrow =>
      intro Γ μ Α Y U inside v β τ₀ τ hv v' he hg
      subst hv
      obtain rfl := Value.eq_deadShrBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using he)
      exact .deadShrBorrow rfl
  case resBorrow =>
      intro Γ μ Α Y U inside res v ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hv hfT hfF v' he hg
      subst hv
      exact .resBorrow (Value.eq_resBorrow_of_eraseCyclicSets he) hfT hfF
  case activatedResBorrow =>
      intro Γ μ Α Y U inside v v_b α β τ_p τ_f hv hf hc ih v' he hg
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      exact .activatedResBorrow rfl hf (ih _ hu (hg.child (e := .loan) rfl rfl))
  case cyclicResBorrow =>
      intro Γ μ Α Y U inside v ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs hv hf v' he hg
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
      exact .cyclicResBorrow rfl hf
  case resLoan =>
      intro Γ μ Α Y U inside v v_c res vis ℓ α₀ β₀ α β τ_p τ_f τs Y₁ hv hY hcs hs hnf hc hf ih v' he hg
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
      rw [← Value.toBC_eq_of_eraseCyclicSets hu] at hs hnf
      exact .resLoan rfl hY hcs hs hnf (ih _ hu (hg.child (e := .loan) rfl rfl)) hf
  case activatedResLoan =>
      intro Γ μ Α Y U inside v v_l α β τ_p τ_c τ_f ηs hv hnf hloan hc ih v' he hg
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      exact .activatedResLoan rfl hnf hloan (ih _ hu (hg.child (e := .loan) rfl rfl))
  case cyclicResLoan =>
      intro Γ μ Α Y U inside v v_c vis ℓ Α_c β₀ β τ_f τs hv hf v' he hg
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
      exact .cyclicResLoan rfl hf
  case box =>
      intro Γ μ Α Y U inside v v_inner hv hc ih v' he hg
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he
      exact .box rfl (ih _ hu (hg.child (e := .deref) rfl rfl))
  case bot =>
      intro Γ μ Α Y U inside v v_inner τ hv v' he hg
      subst hv
      obtain ⟨c', rfl⟩ := Value.eq_botOpt_of_eraseCyclicSets he
      exact .bot rfl
  case tuple =>
      intro Γ μ Α Y U inside v vs Ys Us hv hlenY hsumY hfund hlenU hsumU hUs hc ih v' he hg
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .tuple rfl (by omega) hsumY
        (fun i hi hi' => by
          rw [Value.hiddenOf_eq_of_eraseCyclicSets (hget i hi (by omega))]
          exact hfund i (by omega) hi')
        (by omega) hsumU hUs
        (fun i hi hi' hi'' => ih i (by omega) hi' hi'' _ (hget i hi (by omega))
          (hg.child (e := .field i)
            (by simp [Value.childAt, List.getElem?_eq_getElem (show i < vs.length by omega)])
            (by simp [Value.childAt, List.getElem?_eq_getElem hi])))
  case mutBorrow =>
      intro Γ μ Α Y U inside v v_c ℓ β₀ β τ_p_0 τ_p Y₁ hv hY hcs hs hnf hc ih v' he hg
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
      rw [← Value.toBC_eq_of_eraseCyclicSets hu] at hs hnf
      exact .mutBorrow rfl hY hcs hs hnf (ih _ hu (hg.child (e := .deref) rfl rfl))
  case adt =>
      intro Γ μ Α Y U inside v T T_d n cons αs τs vs ηs γs Γ' Ys Us hv hd hcons hlenτ hn hlenvs
        hfold hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs hc ih v' he hg
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .adt rfl hd hcons hlenτ hn (by omega) hfold hnil hγ hγcs hΓ' (by omega) (by omega)
        (fun hc' => ⟨(hconsY hc').1, (hconsY hc').2.1, fun k hk hk' => by
          rw [Value.hiddenOf_eq_of_eraseCyclicSets (hget k hk (by omega))]
          exact (hconsY hc').2.2 k (by omega) hk'⟩)
        (fun hc' k hk hk' => by
          rw [hnconsY hc' k (by omega) hk',
            Value.hiddenOf_eq_of_eraseCyclicSets (hget k hk (by omega))]) hUs
        (fun k hk hk' hk'' => ih k (by omega) hk' hk'' _ (hget k hk (by omega))
          (hg.child (e := .field k)
            (by simp [Value.childAt, List.getElem?_eq_getElem (show k < vs.length by omega)])
            (by simp [Value.childAt, List.getElem?_eq_getElem hk])))

/-- `Γ, Α ⊢_inside v ≤ ⊥` only depends on `v` up to the stored cyclic sets, provided the sets of
    the cyclic mutable borrows grow (Forgettable-CyclicMutableBorrow checks the content at its
    stored set). -/
theorem ForgettableU.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    {v v' : Value}
    (h : ForgettableU D Δ Γ μ Α Y U inside v) (he : v'.eraseCyclicSets = v.eraseCyclicSets)
    (hg : v.CmbSetsGrow v') :
    ForgettableU D Δ Γ μ Α Y U inside v' :=
  Forgettable.of_eraseCyclicSets_aux h v' he hg

/-- `ForgettableU.of_eraseCyclicSets` at `U = Y`. -/
theorem Forgettable.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {v v' : Value}
    (h : Forgettable D Δ Γ μ Α Y inside v) (he : v'.eraseCyclicSets = v.eraseCyclicSets)
    (hg : v.CmbSetsGrow v') :
    Forgettable D Δ Γ μ Α Y inside v' :=
  Forgettable.of_eraseCyclicSets_aux h v' he hg

/-- `Forgettable.of_eraseCyclicSets` at the root budget `hidden(·)`. -/
theorem Forgettable.of_eraseCyclicSets_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {v v' : Value}
    (h : Forgettable D Δ Γ μ Α v.hiddenOf inside v)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) (hg : v.CmbSetsGrow v') :
    Forgettable D Δ Γ μ Α v'.hiddenOf inside v' := by
  rw [Value.hiddenOf_eq_of_eraseCyclicSets he]
  exact h.of_eraseCyclicSets he hg

theorem CompatType.of_eraseCyclicSets {D : BC.DeclCtx} {v v' : Value} {τ : BC.Value}
    (h : CompatType D v τ) (he : v'.eraseCyclicSets = v.eraseCyclicSets) :
    CompatType D v' τ := by
  unfold CompatType at h ⊢
  rwa [Value.toBC_eq_of_eraseCyclicSets he]

private theorem SharedSubtypeVTB.of_eraseCyclicSets_aux {U : List (Option Lifetime)}
    {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB D Δ U Γ m v τ) :
    ∀ (v' : Value), v'.eraseCyclicSets = v.eraseCyclicSets → SharedSubtypeVTB D Δ U Γ m v' τ := by
  induction h with
  | lit hv hτ hs =>
      intro v' he
      subst hv
      exact .lit (Value.eq_lit_of_eraseCyclicSets he) hτ hs
  | fnPtr hv hτ hs =>
      intro v' he
      subst hv
      exact .fnPtr (Value.eq_fnPtr_of_eraseCyclicSets he) hτ hs
  | symbolicElim hv hτ hs _ =>
      intro v' he
      subst hv
      exact .symbolicElim (Value.eq_lit_of_eraseCyclicSets he) hτ hs
  | symbolicSubtype hv hτ hs _ =>
      intro v' he
      subst hv
      exact .symbolicSubtype (Value.eq_lit_of_eraseCyclicSets he) hτ hs
  | ifThenElseTrue hv hτ hs hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      exact .ifThenElseTrue rfl hτ (ih _ hu) hi
  | ifThenElseFalse hv hτ hi hs ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      exact .ifThenElseFalse rfl hτ hi (ih _ hu)
  | var hv hτ hcontains =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, -⟩ := Value.eq_var_of_eraseCyclicSets he
      exact .var rfl hτ hcontains
  | tuple hv hτ hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .tuple rfl hτ (by omega)
        (fun i hi => by
          have := ih i (by omega) _ (hget i hi (by omega))
          simpa using this)
  | mutBorrow hv hτ hα hcompat _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
      exact .mutBorrow rfl hτ hα hcompat (ih _ hu)
  | mutBorrowExists hv hτ hm hγ hβ hcompat _ hsub ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
      exact .mutBorrowExists rfl hτ hm hγ hβ hcompat (ih _ hu) hsub
  | cyclicMutBorrowExists hv hτ hm hα hcompat hview =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
      exact .cyclicMutBorrowExists rfl hτ hm hα hcompat hview
  | deadMutBorrowExists hv hτ hm hα hcompat hview =>
      intro v' he
      subst hv
      obtain rfl := Value.eq_deadMutBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using he)
      exact .deadMutBorrowExists rfl hτ hm hα hcompat hview
  | mutLoanExists hv hm hα hmem hshared =>
      intro v' he
      subst hv
      exact .mutLoanExists (Value.eq_mutLoan_of_eraseCyclicSets he) hm hα hmem hshared
  | virtualMutLoanExists hv hm hα hmem hshared =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, -⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoanExists rfl hm hα hmem hshared
  | fakeMutLoanExists hv hτ hm hα _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoanExists rfl hτ hm hα (ih _ hu)
  | resBorrowExists hv hm ha hb hmem hcompat hs =>
      intro v' he
      subst hv
      exact .resBorrowExists (Value.eq_resBorrow_of_eraseCyclicSets he) hm ha hb hmem hcompat hs
  | cyclicResBorrowExists hv hτ hm hb hmem hcompat hs =>
      intro v' he
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
      exact .cyclicResBorrowExists rfl hτ hm hb hmem hcompat hs
  | resLoanExists hv hm hμ hμU ha hb hp hi hmem hs ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
      exact .resLoanExists rfl hm hμ hμU ha hb hp (ih _ hu) hmem hs
  | cyclicResLoanExists hv hm hb hmem hs =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
      exact .cyclicResLoanExists rfl hm hb hmem hs
  | mutLoanRightExists hτ hm _ hs ih =>
      intro v' he
      exact .mutLoanRightExists hτ hm (ih _ he) hs
  | resBorrowRightExists hτ hm _ hs ih =>
      intro v' he
      exact .resBorrowRightExists hτ hm (ih _ he) hs
  | lower hm hle hU _ ih =>
      intro v' he
      exact .lower hm hle hU (ih _ he)
  | adtView hv hτ hm hd hlenα hlenτ hcompat hn hfield hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .adtView rfl hτ hm hd hlenα hlenτ hcompat hn hfield (by omega)
        (fun k hk hk' => ih k (by omega) hk' _ (hget k hk (by omega)))
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
      exact .cyclicMutBorrow rfl hτ hα hpromise hcurrent
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' he
      subst hv
      obtain rfl := Value.eq_deadMutBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using he)
      exact .deadMutBorrow rfl hτ hα hpromise hcurrent
  | shrBorrow hv hτ hα hshared =>
      intro v' he
      subst hv
      exact .shrBorrow (Value.eq_shrBorrow_of_eraseCyclicSets he) hτ hα hshared
  | deadShrBorrow hv hτ hα hshared =>
      intro v' he
      subst hv
      obtain rfl := Value.eq_deadShrBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using he)
      exact .deadShrBorrow rfl hτ hα hshared
  | mutLoan hv hα hmem hshared =>
      intro v' he
      subst hv
      exact .mutLoan (Value.eq_mutLoan_of_eraseCyclicSets he) hα hmem hshared
  | cyclicMutLoan hv hmem hshared =>
      intro v' he
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he
      exact .cyclicMutLoan rfl hmem hshared
  | resLoan hv ha hb hp hi hmem hs ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
      exact .resLoan rfl ha hb hp (ih _ hu) hmem hs
  | resBorrow hv ha hb hmem hf hs =>
      intro v' he
      subst hv
      exact .resBorrow (Value.eq_resBorrow_of_eraseCyclicSets he) ha hb hmem hf hs
  | cyclicResLoan hv hb hmem hs =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
      exact .cyclicResLoan rfl hb hmem hs
  | cyclicResBorrow hv ht hb hmem hf hc =>
      intro v' he
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
      exact .cyclicResBorrow rfl ht hb hmem hf hc
  | activatedResLoan hv ht hd hp hc hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      exact .activatedResLoan rfl ht hd hp hc (ih _ hu)
  | activatedResBorrow hv ht hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      exact .activatedResBorrow rfl ht (ih _ hu)
  | activatedResLoanSkip hv hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      exact .activatedResLoanSkip rfl (ih _ hu)
  | activatedResBorrowSkip hv hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      exact .activatedResBorrowSkip rfl (ih _ hu)
  | virtualMutLoan hv hα hmem hshared =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, -⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoan rfl hα hmem hshared
  | fakeMutLoan hv hτ hα _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoan rfl hτ hα (ih _ hu)
  | virtualMutLoanSkip hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoanSkip rfl (ih _ hu)
  | fakeMutLoanSkip hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoanSkip rfl (ih _ hu)
  | ghost hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ :=
        Value.eq_ghost_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
      exact .ghost rfl (ih _ hu)
  | shrLoan hv hτ _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      exact .shrLoan rfl hτ (ih _ hu)
  | box hv hτ _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he
      exact .box rfl hτ (ih _ hu)
  | botBot hv hτ hcompat =>
      intro v' he
      subst hv
      obtain ⟨c', rfl⟩ := Value.eq_botOpt_of_eraseCyclicSets he
      exact .botBot rfl hτ hcompat
  | botEnter hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_bot_of_eraseCyclicSets he
      exact .botEnter rfl (ih _ hu)
  | bot hτ hcompat =>
      intro v' he
      exact .bot hτ (hcompat.of_eraseCyclicSets he)
  | shrLoanLeft hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      exact .shrLoanLeft rfl (ih _ hu)
  | mutLoanRight hτ _ ih =>
      intro v' he
      exact .mutLoanRight hτ (ih _ he)
  | shrLoanRight hτ _ ih =>
      intro v' he
      exact .shrLoanRight hτ (ih _ he)
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      intro v' he
      exact .resLoanDeadRight hτ hdead hpc hcf (ih _ he)
  | resBorrowRight hτ hinner ih =>
      intro v' he
      exact .resBorrowRight hτ (ih _ he)
  | adt hv hτ hd hlenα hlenτ hcompat hm hηs hηρ hfield hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .adt rfl hτ hd hlenα hlenτ hcompat hm hηs hηρ hfield (by omega)
        (fun k hk hk' => ih k (by omega) hk' _ (hget k hk (by omega)))
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .cons rfl hτ hlenτ hcompat (by omega)
        (fun k hk => by
          have := ih k (by omega) _ (hget k hk (by omega))
          simpa using this)

/-- Bounded shared subtyping of an LLBCα value only depends on it up to the stored cyclic
    sets (`SharedSubtypeVT.of_eraseCyclicSets`). -/
theorem SharedSubtypeVTB.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {U : List (Option Lifetime)} {m : BC.ExtSubtypeMode} {v v' : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB D Δ U Γ m v τ)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) : SharedSubtypeVTB D Δ U Γ m v' τ :=
  SharedSubtypeVTB.of_eraseCyclicSets_aux h v' he

/-- Erasing the stored cyclic sets keeps the list held by the root. -/
theorem Value.own_eraseCyclicSets : ∀ v : Value, v.eraseCyclicSets.own = v.own
  | .adt _ _ true _ _ _ _ | .adt _ _ false _ _ _ _ | .bot none _ | .bot (some _) _
  | .var .. | .tuple .. | .mutBorrow .. | .cyclicMutLoan ..
  | .virtualMutLoan .. | .fakeMutLoan .. | .shrLoan .. | .activatedResBorrow ..
  | .cyclicResBorrow .. | .resLoan .. | .activatedResLoan .. | .ghost .. | .cyclicResLoan ..
  | .box .. | .ifThenElse .. | .lit .. | .mutLoan .. | .shrBorrow .. | .deadMutBorrow ..
  | .deadShrBorrow .. | .resBorrow .. | .fnPtr .. => by
      simp only [Value.eraseCyclicSets, Value.own]
  | .cyclicMutBorrow .. => by
      simp only [Value.eraseCyclicSets, Value.own, Value.hiddenOf, Value.hiddenAdt_eraseCyclicSets,
        Value.retained_eraseCyclicSets]

theorem Value.own_eq_of_eraseCyclicSets {u v : Value}
    (h : u.eraseCyclicSets = v.eraseCyclicSets) : u.own = v.own := by
  rw [← Value.own_eraseCyclicSets u, h, Value.own_eraseCyclicSets]

/-- The list held by a dead mutable borrow or an activated reserved loan does not depend on the
    stored cyclic sets. -/
private theorem Value.Bindable.of_eraseCyclicSets {v v' : Value} {ηs : List Lifetime}
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) (h : v.Bindable ηs) : v'.Bindable ηs := by
  cases h with
  | deadMutBorrow hv =>
    subst hv
    exact .deadMutBorrow (Value.eq_deadMutBorrow_of_eraseCyclicSets
      (by simpa only [Value.eraseCyclicSets] using he))
  | activatedResLoan hv =>
    subst hv
    obtain ⟨u, rfl, -⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets
      (by simpa only [Value.eraseCyclicSets] using he)
    exact .activatedResLoan rfl

/-- **A positional typing only depends on the value up to the stored cyclic sets**: erasing
    them keeps the structure, the BC image, the hidden lifetimes and the list `own(·)` of every
    node; HasType-Bot by `Forgettable.of_eraseCyclicSets` (hence the growth of the stored sets
    of the cyclic mutable borrows). -/
theorem HasTypeY.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    ∀ v' : Value, v'.eraseCyclicSets = v.eraseCyclicSets → v.CmbSetsGrow v' →
      HasTypeY D Δ Γ Α Y U v' τ := by
  induction h with
  | exact htgt hY hnf =>
    intro v' he hg
    have hbc := Value.toBC_eq_of_eraseCyclicSets he
    refine .exact (htgt.trans hbc.symm) ?_ (hbc ▸ hnf)
    rw [Value.hiddenOf_eq_of_eraseCyclicSets he, Value.own_eq_of_eraseCyclicSets he]
    exact hY
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    intro v' he hg
    refine .tail (ih v' he hg) hch hY hU hU₁ (fun hne => ?_) hcons hnf
    obtain ⟨ηs, hb, hle⟩ := hbind hne
    exact ⟨ηs, hb.of_eraseCyclicSets he, hle⟩
  | tuple hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs _ ih =>
    intro v' he hg
    subst hsrc
    obtain ⟨us, rfl, hus⟩ :=
      Value.eq_tuple_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
    obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
    exact .tuple rfl htgt (by omega) (by omega) hsum
      (fun i hi hi' => by
        rw [Value.hiddenOf_eq_of_eraseCyclicSets (hget i hi (by omega))]
        exact hfund i (by omega) hi')
      (by omega) hsumU hUs
      (fun i hi hi' hi'' hi''' => ih i (by omega) hi' hi'' hi''' _ (hget i hi (by omega))
        (hg.child (e := .field i)
          (by simp [Value.childAt, List.getElem?_eq_getElem (show i < vs.length by omega)])
          (by simp [Value.childAt, List.getElem?_eq_getElem hi])))
  | cons hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs _ ih =>
    intro v' he hg
    subst hsrc
    obtain ⟨us, rfl, hus⟩ :=
      Value.eq_adt_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
    obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
    exact .cons rfl htgt (by omega) (by omega) hsum
      (fun k hk hk' => by
        rw [Value.hiddenOf_eq_of_eraseCyclicSets (hget k hk (by omega))]
        exact hfund k (by omega) hk')
      (by omega) hsumU hUs
      (fun k hk hk' hk'' hk''' => ih k (by omega) hk' hk'' hk''' _ (hget k hk (by omega))
        (hg.child (e := .field k)
          (by simp [Value.childAt, List.getElem?_eq_getElem (show k < vs.length by omega)])
          (by simp [Value.childAt, List.getElem?_eq_getElem hk])))
  | fold hsrc htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hσ hlen hlenY hsum hfund
      hlenU hsumU hUs hdisjU _ ih =>
    intro v' he hg
    subst hsrc
    obtain ⟨us, rfl, hus⟩ :=
      Value.eq_adt_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
    obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
    exact .fold rfl htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hσ (by omega)
      (by omega) hsum
      (fun k hk hk' => by
        rw [Value.hiddenOf_eq_of_eraseCyclicSets (hget k hk (by omega))]
        exact hfund k (by omega) hk')
      (by omega) hsumU hUs hdisjU
      (fun k hk hk' hk'' hk''' => ih k (by omega) hk' hk'' hk''' _ (hget k hk (by omega))
        (hg.child (e := .field k)
          (by simp [Value.childAt, List.getElem?_eq_getElem (show k < υs.length by omega)])
          (by simp [Value.childAt, List.getElem?_eq_getElem hk])))
  | @cyclicMutBorrow _ _ _ _ _ _ _ ℓ Α_c α _ τ_p_0 τ_p τ_c_0 τ_c _ _ v_c hsrc htgt hge hnf hp hnfp
      hnfp' hY₂ hY₂U hcs hch hnfc _ ih =>
    intro v' he hg
    subst hsrc
    obtain ⟨Α', w', rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets (w := v_c.eraseCyclicSets)
      (by simpa only [Value.eraseCyclicSets] using he)
    have hw' : w'.eraseCyclicSets = v_c.eraseCyclicSets := by
      simpa only [Value.eraseCyclicSets, Value.cyclicMutBorrow.injEq, true_and] using he
    have hh := Value.hiddenOf_eq_of_eraseCyclicSets hw'
    refine .cyclicMutBorrow rfl htgt hge hnf hp hnfp hnfp' (by rw [hh]; exact hY₂) hY₂U hcs hch
      hnfc ?_
    rw [hh]
    exact ih w' hw' (hg.child (e := .cycle) rfl rfl)
  | mutBorrow hsrc htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj _ ih =>
    intro v' he hg
    subst hsrc
    obtain ⟨u, rfl, hu⟩ :=
      Value.eq_mutBorrow_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
    exact .mutBorrow rfl htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj (ih u hu (hg.child (e := .deref) rfl rfl))
  | resLoan hsrc htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj _ ih =>
    intro v' he hg
    subst hsrc
    obtain ⟨u, rfl, hu⟩ :=
      Value.eq_resLoan_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
    exact .resLoan rfl htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj (ih u hu (hg.child (e := .loan) rfl rfl))
  | shrLoanHidden hsrc _ ih =>
    intro v' he hg
    subst hsrc
    obtain ⟨u, rfl, hu⟩ :=
      Value.eq_shrLoan_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
    exact .shrLoanHidden rfl (ih u hu (hg.child (e := .loan) rfl rfl))
  | ghost hsrc _ ih =>
    intro v' he hg
    subst hsrc
    obtain ⟨u, rfl, hu⟩ :=
      Value.eq_ghost_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
    exact .ghost rfl (ih u hu (hg.child (e := .loan) rfl rfl))
  | box hsrc htgt _ ih =>
    intro v' he hg
    subst hsrc
    obtain ⟨u, rfl, hu⟩ :=
      Value.eq_box_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
    exact .box rfl htgt (ih u hu (hg.child (e := .deref) rfl rfl))
  | @bot _ _ _ _ _ v _ _ _ _ htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    intro v' he hg
    have hbc := Value.toBC_eq_of_eraseCyclicSets he
    have hh := Value.hiddenOf_eq_of_eraseCyclicSets he
    refine .bot htgt hY (by rw [hh]; exact hYh) hc (hbc ▸ hch) hxf hcompat ?_
      (hct.of_eraseCyclicSets he) (hbc ▸ hnf)
    show ForgettableU D Δ _ none _ v'.hiddenOf v'.hiddenOf false v'
    rw [hh]
    exact hf.of_eraseCyclicSets he hg
  | ifThenElseTrue hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    intro v' he hg
    subst hsrc
    obtain ⟨u, rfl, hu⟩ :=
      Value.eq_ifThenElse_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
    exact .ifThenElseTrue rfl htgt hYv hUv hUvY hdisj hnf (ih u hu (hg.child (e := .ifThenElse) rfl rfl))
  | ifThenElseFalse hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    intro v' he hg
    subst hsrc
    obtain ⟨u, rfl, hu⟩ :=
      Value.eq_ifThenElse_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
    exact .ifThenElseFalse rfl htgt hYv hUv hUvY hdisj hnf (ih u hu (hg.child (e := .ifThenElse) rfl rfl))

theorem HasType.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v v' : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ) (he : v'.eraseCyclicSets = v.eraseCyclicSets)
    (hg : v.CmbSetsGrow v') :
    HasType D Δ Γ Α v' τ := by
  unfold HasType at h ⊢
  rw [Value.hiddenOf_eq_of_eraseCyclicSets he]
  exact HasTypeY.of_eraseCyclicSets h v' he hg

/-! ### Shared subtyping ignores stored cyclic sets -/

private theorem SharedSubtypeVT.of_eraseCyclicSets_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m v τ) :
    ∀ (v' : Value), v'.eraseCyclicSets = v.eraseCyclicSets → SharedSubtypeVT D Δ Γ m v' τ := by
  induction h with
  | lit hv hτ hs =>
      intro v' he
      subst hv
      exact .lit (Value.eq_lit_of_eraseCyclicSets he) hτ hs
  | fnPtr hv hτ hs =>
      intro v' he
      subst hv
      exact .fnPtr (Value.eq_fnPtr_of_eraseCyclicSets he) hτ hs
  | symbolicElim hv hτ hs _ =>
      intro v' he
      subst hv
      exact .symbolicElim (Value.eq_lit_of_eraseCyclicSets he) hτ hs
  | symbolicSubtype hv hτ hs _ =>
      intro v' he
      subst hv
      exact .symbolicSubtype (Value.eq_lit_of_eraseCyclicSets he) hτ hs
  | ifThenElseTrue hv hτ hs hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      exact .ifThenElseTrue rfl hτ (ih _ hu) hi
  | ifThenElseFalse hv hτ hi hs ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      exact .ifThenElseFalse rfl hτ hi (ih _ hu)
  | var hv hτ hcontains =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, -⟩ := Value.eq_var_of_eraseCyclicSets he
      exact .var rfl hτ hcontains
  | tuple hv hτ hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .tuple rfl hτ (by omega)
        (fun i hi => by
          have := ih i (by omega) _ (hget i hi (by omega))
          simpa using this)
  | mutBorrow hv hτ hα hcompat _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
      exact .mutBorrow rfl hτ hα hcompat (ih _ hu)
  | mutBorrowExists hv hτ hm hγ hβ hcompat _ hsub ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
      exact .mutBorrowExists rfl hτ hm hγ hβ hcompat (ih _ hu) hsub
  | cyclicMutBorrowExists hv hτ hm hα hcompat hview =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
      exact .cyclicMutBorrowExists rfl hτ hm hα hcompat hview
  | deadMutBorrowExists hv hτ hm hα hcompat hview =>
      intro v' he
      subst hv
      obtain rfl := Value.eq_deadMutBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using he)
      exact .deadMutBorrowExists rfl hτ hm hα hcompat hview
  | mutLoanExists hv hm hα hmem hshared =>
      intro v' he
      subst hv
      exact .mutLoanExists (Value.eq_mutLoan_of_eraseCyclicSets he) hm hα hmem hshared
  | virtualMutLoanExists hv hm hα hmem hshared =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, -⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoanExists rfl hm hα hmem hshared
  | fakeMutLoanExists hv hτ hm hα _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoanExists rfl hτ hm hα (ih _ hu)
  | resBorrowExists hv hm ha hb hmem hcompat hs =>
      intro v' he
      subst hv
      exact .resBorrowExists (Value.eq_resBorrow_of_eraseCyclicSets he) hm ha hb hmem hcompat hs
  | cyclicResBorrowExists hv hτ hm hb hmem hcompat hs =>
      intro v' he
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
      exact .cyclicResBorrowExists rfl hτ hm hb hmem hcompat hs
  | resLoanExists hv hm hμ ha hb hp hi hmem hs ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
      exact .resLoanExists rfl hm hμ ha hb hp (ih _ hu) hmem hs
  | cyclicResLoanExists hv hm hb hmem hs =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
      exact .cyclicResLoanExists rfl hm hb hmem hs
  | mutLoanRightExists hτ hm _ hs ih =>
      intro v' he
      exact .mutLoanRightExists hτ hm (ih _ he) hs
  | resBorrowRightExists hτ hm _ hs ih =>
      intro v' he
      exact .resBorrowRightExists hτ hm (ih _ he) hs
  | lower hm hle _ ih =>
      intro v' he
      exact .lower hm hle (ih _ he)
  | adtView hv hτ hm hd hlenα hlenτ hcompat hn hfield hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .adtView rfl hτ hm hd hlenα hlenτ hcompat hn hfield (by omega)
        (fun k hk hk' => ih k (by omega) hk' _ (hget k hk (by omega)))
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
      exact .cyclicMutBorrow rfl hτ hα hpromise hcurrent
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' he
      subst hv
      obtain rfl := Value.eq_deadMutBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using he)
      exact .deadMutBorrow rfl hτ hα hpromise hcurrent
  | shrBorrow hv hτ hα hshared =>
      intro v' he
      subst hv
      exact .shrBorrow (Value.eq_shrBorrow_of_eraseCyclicSets he) hτ hα hshared
  | deadShrBorrow hv hτ hα hshared =>
      intro v' he
      subst hv
      obtain rfl := Value.eq_deadShrBorrow_of_eraseCyclicSets
        (by simpa only [Value.eraseCyclicSets] using he)
      exact .deadShrBorrow rfl hτ hα hshared
  | mutLoan hv hα hmem hshared =>
      intro v' he
      subst hv
      exact .mutLoan (Value.eq_mutLoan_of_eraseCyclicSets he) hα hmem hshared
  | cyclicMutLoan hv hmem hshared =>
      intro v' he
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he
      exact .cyclicMutLoan rfl hmem hshared
  | resLoan hv ha hb hp hi hmem hs ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
      exact .resLoan rfl ha hb hp (ih _ hu) hmem hs
  | resBorrow hv ha hb hmem hf hs =>
      intro v' he
      subst hv
      exact .resBorrow (Value.eq_resBorrow_of_eraseCyclicSets he) ha hb hmem hf hs
  | cyclicResLoan hv hb hmem hs =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
      exact .cyclicResLoan rfl hb hmem hs
  | cyclicResBorrow hv ht hb hmem hf hc =>
      intro v' he
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
      exact .cyclicResBorrow rfl ht hb hmem hf hc
  | activatedResLoan hv ht hd hp hc hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      exact .activatedResLoan rfl ht hd hp hc (ih _ hu)
  | activatedResBorrow hv ht hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      exact .activatedResBorrow rfl ht (ih _ hu)
  | activatedResLoanSkip hv hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      exact .activatedResLoanSkip rfl (ih _ hu)
  | activatedResBorrowSkip hv hi ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      exact .activatedResBorrowSkip rfl (ih _ hu)
  | virtualMutLoan hv hα hmem hshared =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, -⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoan rfl hα hmem hshared
  | fakeMutLoan hv hτ hα _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoan rfl hτ hα (ih _ hu)
  | virtualMutLoanSkip hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoanSkip rfl (ih _ hu)
  | fakeMutLoanSkip hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoanSkip rfl (ih _ hu)
  | ghost hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ :=
        Value.eq_ghost_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
      exact .ghost rfl (ih _ hu)
  | shrLoan hv hτ _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      exact .shrLoan rfl hτ (ih _ hu)
  | box hv hτ _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he
      exact .box rfl hτ (ih _ hu)
  | botBot hv hτ hcompat =>
      intro v' he
      subst hv
      obtain ⟨c', rfl⟩ := Value.eq_botOpt_of_eraseCyclicSets he
      exact .botBot rfl hτ hcompat
  | botEnter hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_bot_of_eraseCyclicSets he
      exact .botEnter rfl (ih _ hu)
  | bot hτ hcompat =>
      intro v' he
      exact .bot hτ (hcompat.of_eraseCyclicSets he)
  | shrLoanLeft hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      exact .shrLoanLeft rfl (ih _ hu)
  | mutLoanRight hτ _ ih =>
      intro v' he
      exact .mutLoanRight hτ (ih _ he)
  | shrLoanRight hτ _ ih =>
      intro v' he
      exact .shrLoanRight hτ (ih _ he)
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      intro v' he
      exact .resLoanDeadRight hτ hdead hpc hcf (ih _ he)
  | resBorrowRight hτ hinner ih =>
      intro v' he
      exact .resBorrowRight hτ (ih _ he)
  | adt hv hτ hd hlenα hlenτ hcompat hm hηs hηρ hfield hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .adt rfl hτ hd hlenα hlenτ hcompat hm hηs hηρ hfield (by omega)
        (fun k hk hk' => ih k (by omega) hk' _ (hget k hk (by omega)))
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .cons rfl hτ hlenτ hcompat (by omega)
        (fun k hk => by
          have := ih k (by omega) _ (hget k hk (by omega))
          simpa using this)

/-- Shared subtyping of an LLBCα value only depends on it up to the stored cyclic
    sets. -/
theorem SharedSubtypeVT.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} {v v' : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ m v τ)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) : SharedSubtypeVT D Δ Γ m v' τ :=
  SharedSubtypeVT.of_eraseCyclicSets_aux h v' he

/-! ### Well-formedness after growing stored cyclic sets -/

/-- The stored cyclic sets of `v'` grow those of `v` at the same paths, and every
    new member of the set of a cyclic mutable loan or cyclic reserved borrow (the
    pair's *anchor*, where `Value.WellFormed` checks coverage) is covered at the
    index `Value.alphaAt` reaches at that anchor in `v`. -/
def Value.EnlargeHyps (Γ : LftCtx) (Α : BC.LftSet) (v v' : Value) : Prop :=
  (∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {A A' : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
    Read v P (.cyclicMutLoan vis ℓ A α τ_f τs) →
    Read v' P (.cyclicMutLoan vis ℓ A' α τ_f τs) →
    ∀ γ, some γ ∈ A' → some γ ∈ A ∨
      ∃ x ∈ Value.alphaAt Γ Α v P, LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) ∧
  (∀ {P : PathElems} {ℓ : LoanId} {A A' : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c c' : Value},
    Read v P (.cyclicMutBorrow ℓ A β τ_p_0 τ_p τ_c_0 τ_c c) →
    Read v' P (.cyclicMutBorrow ℓ A' β τ_p_0 τ_p τ_c_0 τ_c c') → A ⊆ A') ∧
  (∀ {P : PathElems} {ℓ : LoanId} {A A' : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
    Read v P (.cyclicResBorrow ℓ A β₀ β τ_f_0 τ_f τ_p τs) →
    Read v' P (.cyclicResBorrow ℓ A' β₀ β τ_f_0 τ_f τ_p τs) →
    ∀ γ, some γ ∈ A' → some γ ∈ A ∨
      ∃ x ∈ BC.LftSet.filterLe Γ (some β₀) (Value.alphaAt Γ Α v P),
        LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) ∧
  (∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {A A' : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {c c' : Value},
    Read v P (.cyclicResLoan vis ℓ A β₀ β τ_f τs c) →
    Read v' P (.cyclicResLoan vis ℓ A' β₀ β τ_f τs c') → A ⊆ A')

theorem Value.EnlargeHyps.child {Γ : LftCtx} {Α Α₁ : BC.LftSet} {v v' c c' : Value}
    {e : PathElem} (h : Value.EnlargeHyps Γ Α v v')
    (hc : v.childAt e = some c) (hc' : v'.childAt e = some c')
    (hα : ∀ P, Value.alphaAt Γ Α v (e :: P) = Value.alphaAt Γ Α₁ c P) :
    Value.EnlargeHyps Γ Α₁ c c' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro P vis ℓ A A' α τ_f τs hr hr'
    have := h.1 (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c', hc', hr'⟩)
    rwa [hα] at this
  case refine_2 =>
    intro P ℓ A A' β τ_p_0 τ_p τ_c_0 τ_c d d' hr hr'
    exact h.2.1 (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c', hc', hr'⟩)
  case refine_3 =>
    intro P ℓ A A' β₀ β τ_f_0 τ_f τ_p τs hr hr'
    have := h.2.2.1 (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c', hc', hr'⟩)
    rwa [hα] at this
  case refine_4 =>
    intro P vis ℓ A A' β₀ β τ_f τs d d' hr hr'
    exact h.2.2.2 (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c', hc', hr'⟩)

theorem Values.WellFormed.of_getElem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {ad : Bool} :
    ∀ {vs : List Value}, (∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ Α ad) →
      Values.WellFormed D Δ Γ Α vs ad
  | [], _ => trivial
  | v :: vs, h =>
      ⟨h 0 (by simp), Values.WellFormed.of_getElem (fun i hi => by
        have := h (i + 1) (by simp; omega)
        rwa [List.getElem_cons_succ] at this)⟩

private theorem Value.WellFormed.enlarge_aux {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ n, ∀ {v v' : Value} {Α : BC.LftSet} {ad : Bool}, sizeOf v < n →
      v.WellFormed D Δ Γ Α ad → v'.eraseCyclicSets = v.eraseCyclicSets →
      Value.EnlargeHyps Γ Α v v' → v'.WellFormed D Δ Γ Α ad := by
  intro n
  induction n with
  | zero => intro v v' Α ad hsize; omega
  | succ n ih =>
    intro v v' Α ad hsize hwf he hh
    cases v with
    | lit q l =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_lit_of_eraseCyclicSets he]
        exact hwf
    | fnPtr f τs τ_fn τ_fn_0 =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_fnPtr_of_eraseCyclicSets he]
        exact hwf
    | var name c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_var_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by simp only [Value.var.sizeOf_spec] at hsize; omega
        obtain ⟨τ, hτ, hwfc, hty, hfr, hbc, hforget⟩ := hwf
        exact ⟨τ, hτ, ih hcs hwfc hu.symm (hh.child (e := .var) rfl rfl (fun _ => rfl)),
          hty.of_eraseCyclicSets hu.symm (Value.CmbSetsGrow.child (e := .var) hh.2.1 rfl rfl), hfr.of_eraseCyclicSets hu.symm, hbc,
          fun hf => (hforget hf).of_eraseCyclicSets_root hu.symm
            (Value.CmbSetsGrow.child (e := .var) hh.2.1 rfl rfl)⟩
    | tuple vs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he
        obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
        refine Values.WellFormed.of_getElem (fun i hi => ?_)
        have hi' : i < vs.length := by omega
        have hcs : sizeOf vs[i] < n := by
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi')
          simp only [Value.tuple.sizeOf_spec] at hsize
          omega
        refine ih hcs (Values.WellFormed.get hwf i hi') (hget i hi hi')
          (hh.child (e := .field i) (by simp [Value.childAt, List.getElem?_eq_getElem hi'])
            (by simp [Value.childAt, List.getElem?_eq_getElem hi]) (fun P => ?_))
        simp only [Value.alphaAt, List.getElem?_eq_getElem hi']
    | mutLoan vis ℓ α₀ α τ_f τs =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_mutLoan_of_eraseCyclicSets he]
        exact hwf
    | mutBorrow ℓ α₀ α τ_p_0 τ_p c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega
        obtain ⟨hle, hcompat, hpin, hwfc, hbc⟩ := hwf
        exact ⟨hle, hcompat.of_eraseCyclicSets hu, hpin,
          ih hcs hwfc hu (hh.child (e := .deref) rfl rfl (fun _ => rfl)), hbc⟩
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_deadMutBorrow_of_eraseCyclicSets he]
        exact hwf
    | cyclicMutLoan vis ℓ A α τ_f τs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨A', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he
        have hroot := hh.1 (P := []) (Read.base rfl rfl) (Read.base rfl rfl)
        obtain ⟨hvis, hcov, hseq, hbf, hbs⟩ := hwf
        refine ⟨hvis, fun γ hγ => ?_, hseq, hbf, hbs⟩
        rcases hroot γ hγ with hold | hnew
        case inl => exact hcov γ hold
        case inr => exact Or.inr hnew
    | cyclicMutBorrow ℓ A β τ_p_0 τ_p τ_c_0 τ_c c =>
        have he' := he
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨A', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
        have hu : u.eraseCyclicSets = c.eraseCyclicSets := by
          simpa [Value.eraseCyclicSets] using he'
        have hcs : sizeOf c < n := by
          simp only [Value.cyclicMutBorrow.sizeOf_spec] at hsize; omega
        have hsub := hh.2.1 (P := []) (Read.base rfl rfl) (Read.base rfl rfl)
        obtain ⟨hcompat, hdead, hty, hwfc, hbp, hbc⟩ := hwf
        exact ⟨hcompat, hdead, hty.of_eraseCyclicSets hu (Value.CmbSetsGrow.child (e := .cycle) hh.2.1 rfl rfl),
          (ih hcs hwfc hu (hh.child (e := .cycle) rfl rfl (fun _ => rfl))).mono_alpha hsub,
          hbp, hbc⟩
    | virtualMutLoan α₀ α c τ_f τs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.virtualMutLoan.sizeOf_spec] at hsize; omega
        obtain ⟨hwfc, hle, hty, hseq, hforget, hbf, hbs⟩ := hwf
        exact ⟨ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl)), hle,
          hty.of_eraseCyclicSets hu (Value.CmbSetsGrow.child (e := .loan) hh.2.1 rfl rfl), hseq, hforget.of_eraseCyclicSets_root hu
            (Value.CmbSetsGrow.child (e := .loan) hh.2.1 rfl rfl), hbf, hbs⟩
    | fakeMutLoan α c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega
        exact ih (v' := u) hcs hwf hu (hh.child (e := .loan) rfl rfl (fun _ => rfl))
    | shrLoan vis ℓ α c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.shrLoan.sizeOf_spec] at hsize; omega
        obtain ⟨hvis, hwfc⟩ := hwf
        exact ⟨hvis, ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl))⟩
    | shrBorrow ℓ α₀ τ₀ α τ =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_shrBorrow_of_eraseCyclicSets he]
        exact hwf
    | deadShrBorrow α τ₀ τ =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_deadShrBorrow_of_eraseCyclicSets he]
        exact hwf
    | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
        simp only [Value.eraseCyclicSets] at he
        rw [Value.eq_resBorrow_of_eraseCyclicSets he]
        exact hwf
    | activatedResBorrow α τ_p β τ_f c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.activatedResBorrow.sizeOf_spec] at hsize; omega
        obtain ⟨hbc, hwfc, hty⟩ := hwf
        exact ⟨hbc, ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl)),
          hty.of_eraseCyclicSets hu (Value.CmbSetsGrow.child (e := .loan) hh.2.1 rfl rfl)⟩
    | cyclicResBorrow ℓ A β₀ β τ_f_0 τ_f τ_p τs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨A', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
        have hroot := hh.2.2.1 (P := []) (Read.base rfl rfl) (Read.base rfl rfl)
        obtain ⟨hle, hcov, hrest⟩ := hwf
        refine ⟨hle, fun γ hγ => ?_, hrest⟩
        rcases hroot γ hγ with hold | hnew
        case inl => exact hcov γ hold
        case inr => exact Or.inr hnew
    | resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.resLoan.sizeOf_spec] at hsize; omega
        obtain ⟨h₁, h₂, h₃, hwfc, hcompat, hc, hseq, hres, hvis, hbp, hbf, hbs⟩ := hwf
        refine ⟨h₁, h₂, h₃, ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl)),
          hcompat.of_eraseCyclicSets hu, hc, hseq, fun hr => ?_, hvis, hbp, hbf, hbs⟩
        obtain ⟨hdead, hty, hforget⟩ := hres hr
        exact ⟨hdead, hty.of_eraseCyclicSets hu (Value.CmbSetsGrow.child (e := .loan) hh.2.1 rfl rfl), hforget.of_eraseCyclicSets_root hu
          (Value.CmbSetsGrow.child (e := .loan) hh.2.1 rfl rfl)⟩
    | activatedResLoan α τ_p τ_c β τ_f c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.activatedResLoan.sizeOf_spec] at hsize; omega
        obtain ⟨hdead, hbc, hwfc, hty⟩ := hwf
        exact ⟨hdead, hbc, ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl)),
          hty.of_eraseCyclicSets hu (Value.CmbSetsGrow.child (e := .loan) hh.2.1 rfl rfl)⟩
    | cyclicResLoan vis ℓ A β₀ β τ_f τs c =>
        have he' := he
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨A', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
        have hu : u.eraseCyclicSets = c.eraseCyclicSets := by
          simpa [Value.eraseCyclicSets] using he'
        have hcs : sizeOf c < n := by
          simp only [Value.cyclicResLoan.sizeOf_spec] at hsize; omega
        have hsub := hh.2.2.2 (P := []) (Read.base rfl rfl) (Read.base rfl rfl)
        obtain ⟨hle, hvis, hseq, hwfc, hforget, hbf, hbs⟩ := hwf
        exact ⟨hle, hvis, hseq,
          (ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl))).mono_alpha hsub,
          (hforget.of_eraseCyclicSets_root hu
            (Value.CmbSetsGrow.child (e := .loan) hh.2.1 rfl rfl)).mono_alpha hsub, hbf, hbs⟩
    | box c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by simp only [Value.box.sizeOf_spec] at hsize; omega
        exact ih (v' := u) hcs hwf hu (hh.child (e := .deref) rfl rfl (fun _ => rfl))
    | ghost c ηs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_ghost_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by simp only [Value.ghost.sizeOf_spec] at hsize; omega
        exact ih (v' := u) hcs hwf hu (hh.child (e := .loan) rfl rfl (fun _ => rfl))
    | adt T k cons αs τs vs ηs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
        obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
        obtain ⟨⟨T_d, hd, hcons, hα, hτ, hk, hηs, hfields⟩, hwfs, hbs⟩ := hwf
        refine ⟨⟨T_d, hd, hcons, hα, hτ, hk, hηs, fun τf hτf => ?_⟩, ?_, hbs⟩
        case refine_1 =>
          obtain ⟨hl, hcompat, hty⟩ := hfields τf hτf
          refine ⟨by omega, fun i hi hi' => ?_, fun hc => ?_⟩
          case refine_1 =>
            exact (hcompat i (by omega) hi').of_eraseCyclicSets (hget i hi (by omega))
          case refine_2 =>
            obtain ⟨hsome, hlenη, hty⟩ := hty hc
            exact ⟨hsome, hlenη, fun i hi hi' =>
              (hty i (by omega) hi').of_eraseCyclicSets (hget i hi (by omega))
                (Value.CmbSetsGrow.child (e := .field i) hh.2.1
                  (by simp [Value.childAt, List.getElem?_eq_getElem (show i < vs.length by omega)])
                  (by simp [Value.childAt, List.getElem?_eq_getElem hi]))⟩
        case refine_2 =>
          refine Values.WellFormed.of_getElem (fun i hi => ?_)
          have hi' : i < vs.length := by omega
          have hcs : sizeOf vs[i] < n := by
            have := List.sizeOf_lt_of_mem (List.getElem_mem hi')
            simp only [Value.adt.sizeOf_spec] at hsize
            omega
          refine ih hcs (Values.WellFormed.get hwfs i hi') (hget i hi hi')
            (hh.child (e := .field i) (by simp [Value.childAt, List.getElem?_eq_getElem hi'])
              (by simp [Value.childAt, List.getElem?_eq_getElem hi]) (fun P => ?_))
          simp only [Value.alphaAt, List.getElem?_eq_getElem hi']
    | bot oc τ =>
        cases oc with
        | none =>
            simp only [Value.eraseCyclicSets] at he
            rw [Value.eq_botNone_of_eraseCyclicSets he]
            exact hwf
        | some c =>
            simp only [Value.eraseCyclicSets] at he
            obtain ⟨u, rfl, hu⟩ := Value.eq_bot_of_eraseCyclicSets he
            have hcs : sizeOf c < n := by
              simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec] at hsize
              omega
            obtain ⟨hforget, hcompat, hwfc, hbc⟩ := hwf
            exact ⟨hforget.of_eraseCyclicSets_root hu (Value.CmbSetsGrow.child (e := .bot) hh.2.1 rfl rfl), hcompat.of_eraseCyclicSets hu,
              ih hcs hwfc hu (hh.child (e := .bot) rfl rfl (fun _ => rfl)), hbc⟩
    | ifThenElse sym b c τ_i_0 τ =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega
        obtain ⟨hwfc, hbc, hcompat, hpin⟩ := hwf
        exact ⟨ih hcs hwfc hu (hh.child (e := .ifThenElse) rfl rfl (fun _ => rfl)), hbc,
          hcompat.of_eraseCyclicSets hu, hpin⟩

/-- **Growing stored cyclic sets preserves well-formedness**, provided every new
    member of an anchor's set is covered at the anchor's index. -/
theorem Value.WellFormed.enlarge {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {ad : Bool} {v v' : Value} (hwf : v.WellFormed D Δ Γ Α ad)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) (hh : Value.EnlargeHyps Γ Α v v') :
    v'.WellFormed D Δ Γ Α ad :=
  Value.WellFormed.enlarge_aux (sizeOf v + 1) (Nat.lt_succ_self _) hwf he hh

/-! ### Environments whose stored cyclic sets grew -/

/-- The sets stored in the cyclic mutable borrows and cyclic reserved loans of `Ω'`
    contain those stored at the same paths in `Ω`. -/
def Env.CyclicSetsGrow (Ω Ω' : Env) : Prop :=
  (∀ {π : Path} {ℓ : LoanId} {A A' : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c c' : Value},
    EnvRead Ω π (.cyclicMutBorrow ℓ A β τ_p_0 τ_p τ_c_0 τ_c c) →
    EnvRead Ω' π (.cyclicMutBorrow ℓ A' β τ_p_0 τ_p τ_c_0 τ_c c') → A ⊆ A') ∧
  (∀ {π : Path} {vis : Bool} {ℓ : LoanId} {A A' : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {c c' : Value},
    EnvRead Ω π (.cyclicResLoan vis ℓ A β₀ β τ_f τs c) →
    EnvRead Ω' π (.cyclicResLoan vis ℓ A' β₀ β τ_f τs c') → A ⊆ A')

/-- Growing environments grow the stored sets of the cyclic mutable borrows of two values read
    at the same path. -/
theorem Env.CyclicSetsGrow.read {Ω Ω' : Env} (hg : Env.CyclicSetsGrow Ω Ω') {π : Path}
    {v v' : Value} (hr : EnvRead Ω π v) (hr' : EnvRead Ω' π v') : v.CmbSetsGrow v' := by
  obtain ⟨pos, projs⟩ := π
  exact fun h h' => hg.1 (hr.append h) (hr'.append h')

/-- A binding of `Ω'` has a binding of `Ω` with the same binder, the same erasure and smaller
    stored sets of cyclic mutable borrows, when `Ω'` grows the stored sets of `Ω`. -/
theorem Env.CyclicSetsEq.mem_bindings_grow {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω')
    (hg : Env.CyclicSetsGrow Ω Ω') {p' : Binder × Value} (hp : p' ∈ Ω'.bindings) :
    ∃ v, (p'.1, v) ∈ Ω.bindings ∧ p'.2.eraseCyclicSets = v.eraseCyclicSets ∧
      v.CmbSetsGrow p'.2 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have hm := congrArg (fun Ω => Ω.bindings[i]?) h
  simp only [Env.eraseCyclicSets_bindings, List.getElem?_map, hi, Option.map_some] at hm
  obtain ⟨⟨b, v⟩, hv, hbv⟩ := Option.map_eq_some_iff.mp hm
  simp only [Prod.mk.injEq] at hbv
  obtain ⟨rfl, hev⟩ := hbv
  have hl : Ω.lookup i = some v := by simp [Env.lookup, hv]
  have hl' : Ω'.lookup i = some p'.2 := by simp [Env.lookup, hi]
  refine ⟨v, List.mem_of_getElem? hv, hev.symm, fun hr hr' => ?_⟩
  exact hg.1 (π := ⟨i, _⟩) (.base hl hr) (.base hl' hr')

/-- **Coverage of the new members at the anchors.** Every member of the set stored in
    a cyclic mutable loan (resp. cyclic reserved borrow) of `Ω'` that is not already
    stored at the same path in `Ω` is a live member *kept* in the index at which
    `Value.WellFormed` reaches that anchor in `Ω`, `Ω.alphaAt Γ π` (resp. its
    `filterLe β₀`) — the form EnlargeWalk provides, which implies the live coverage
    conjunct of `Value.WellFormed` for the new members. A reserved anchor receiving new
    members is moreover not inside a type-variable payload (`PathElem.var ∉ π.projs`),
    so that `Env.alphaAt` is realized by an `OuterSharedLoans` walk
    (`Env.outerSharedLoans_alphaAt_of_noVar`), as `cyclic_sets_covered` requires. -/
def Env.EnlargeCovered (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  (∀ {π : Path} {vis : Bool} {ℓ : LoanId} {A A' : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.cyclicMutLoan vis ℓ A α τ_f τs) →
    EnvRead Ω' π (.cyclicMutLoan vis ℓ A' α τ_f τs) →
    ∀ γ, some γ ∈ A' → some γ ∈ A ∨ (some γ ∈ Ω.alphaAt Γ π ∧ BC.LftLive Γ γ)) ∧
  (∀ {π : Path} {ℓ : LoanId} {A A' : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
    EnvRead Ω π (.cyclicResBorrow ℓ A β₀ β τ_f_0 τ_f τ_p τs) →
    EnvRead Ω' π (.cyclicResBorrow ℓ A' β₀ β τ_f_0 τ_f τ_p τs) →
    ∀ γ, some γ ∈ A' → some γ ∈ A ∨
      (some γ ∈ BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π) ∧ BC.LftLive Γ γ ∧
        PathElem.var ∉ π.projs))

/-- The kept form of `Env.EnlargeCovered` implies the live coverage form. -/
theorem Env.enlargeCovered_live {Γ : LftCtx} {X : BC.LftSet} {γ : Lifetime}
    (hx : some γ ∈ X) (hlive : BC.LftLive Γ γ) :
    ∃ x ∈ X, LftLe Γ (some γ) x ∧ ¬ LftDead Γ x :=
  ⟨some γ, hx, BC.LftLe.refl rfl, fun hd => hd.not_live hlive⟩

theorem Env.enlargeHyps_of_lookup {Γ : LftCtx} {Ω Ω' : Env}
    (hgrow : Env.CyclicSetsGrow Ω Ω') (hcov : Env.EnlargeCovered Γ Ω Ω')
    {i : Nat} {v v' : Value} (hl : Ω.lookup i = some v) (hl' : Ω'.lookup i = some v') :
    Value.EnlargeHyps Γ ∅ v v' := by
  have hα : ∀ P, Ω.alphaAt Γ ⟨i, P⟩ = Value.alphaAt Γ ∅ v P := by
    intro P
    simp only [Env.alphaAt, hl]
  refine ⟨?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro P vis ℓ A A' α τ_f τs hr hr' γ hγ
    rcases hcov.1 (π := ⟨i, P⟩) (.base hl hr) (.base hl' hr') γ hγ with hold | ⟨hkept, hlive⟩
    case inl => exact Or.inl hold
    case inr =>
      rw [hα] at hkept
      exact Or.inr (Env.enlargeCovered_live hkept hlive)
  case refine_2 =>
    intro P ℓ A A' β τ_p_0 τ_p τ_c_0 τ_c c c' hr hr'
    exact hgrow.1 (π := ⟨i, P⟩) (.base hl hr) (.base hl' hr')
  case refine_3 =>
    intro P ℓ A A' β₀ β τ_f_0 τ_f τ_p τs hr hr' γ hγ
    rcases hcov.2 (π := ⟨i, P⟩) (.base hl hr) (.base hl' hr') γ hγ with
      hold | ⟨hkept, hlive, -⟩
    case inl => exact Or.inl hold
    case inr =>
      rw [hα] at hkept
      exact Or.inr (Env.enlargeCovered_live hkept hlive)
  case refine_4 =>
    intro P vis ℓ A A' β₀ β τ_f τs c c' hr hr'
    exact hgrow.2 (π := ⟨i, P⟩) (.base hl hr) (.base hl' hr')

/-- Every binding of `Ω'` is well formed when `Ω'` grows the stored cyclic sets of
    the well-formed `Ω` with covered members. -/
theorem Env.bindingsWf_of_enlarge {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {ad : Bool}
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ ad)
    (heq : Env.CyclicSetsEq Ω Ω') (hgrow : Env.CyclicSetsGrow Ω Ω')
    (hcov : Env.EnlargeCovered Γ Ω Ω') :
    ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ ∅ ad := by
  intro p hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have hl' : Ω'.lookup i = some p.2 := by simp [Env.lookup, hi]
  obtain ⟨v, hl, he⟩ := heq.symm.lookup hl'
  obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
  exact (hwf (b, v) hmem).enlarge he (Env.enlargeHyps_of_lookup hgrow hcov hl hl')

/-- **Transport of the cross-value obligations.** Every field of `Env.WellFormed`
    other than `bindingsWf` only inspects values up to stored cyclic sets, together
    with the agreement of the two halves of every cyclic pair, and the growth of the stored
    sets of the cyclic mutable borrows (whose contents the cyclic typings may forget). -/
theorem Env.WellFormed.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (heq : Env.CyclicSetsEq Ω Ω') (hagree : Ω'.CyclicSetsAgree)
    (hgrow : Env.CyclicSetsGrow Ω Ω')
    (hbind : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ ∅ ad) :
    Env.WellFormed D Δ Γ Ω' ad := by
  have back : ∀ {π : Path} {w : Value}, EnvRead Ω' π w →
      ∃ v, EnvRead Ω π v ∧ w.eraseCyclicSets = v.eraseCyclicSets :=
    fun hr => EnvRead.cyclicSetsEq hr heq.symm
  have fwd : ∀ {π : Path} {v : Value}, EnvRead Ω π v →
      ∃ w, EnvRead Ω' π w ∧ w.eraseCyclicSets = v.eraseCyclicSets := by
    intro π v hr
    obtain ⟨w, hw, he⟩ := EnvRead.cyclicSetsEq hr heq
    exact ⟨w, hw, he.symm⟩
  have hrb : Env.ReadsBack Ω' Ω := fun hr => back hr
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := hbind
      mlToMb := ?mlToMb
      mbToMl := ?mbToMl
      cmlToCmb := ?cmlToCmb
      cmbToCml := ?cmbToCml
      rlToRb := ?rlToRb
      rbToRl := ?rbToRl
      crlToCrb := ?crlToCrb
      crbToCrl := ?crbToCrl
      loanUnique := Env.ReadsBack.loansUnique hrb hwf.loanUnique
      borrowUnique := Env.ReadsBack.borrowsUnique hrb hwf.borrowUnique
      sbToSl := ?sbToSl
      symbolicAgreement := ?symbolicAgreement
      symbolicConditionalAgreement := ?symbolicConditionalAgreement
      conditionalAgreement := ?conditionalAgreement
      cmbContent := ?cmbContent
      crlContent := ?crlContent }
  case cmbContent =>
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨v, hv, he⟩ := back hr
    have he' := he
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he.symm
    have hu : v_c.eraseCyclicSets = u.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using he'
    obtain ⟨π_l, vis, α, τ_f, τs, hl, hty⟩ := hwf.cmbContent hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets hew
    have hA := hagree.1 hw hr
    subst hA
    exact ⟨π_l, vis, α, τ_f, τs, hw,
      hty.of_eraseCyclicSets hu (Value.CmbSetsGrow.child (e := .cycle) (hgrow.read hv hr) rfl rfl)⟩
  case crlContent =>
    intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨v, hv, he⟩ := back hr
    have he' := he
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he.symm
    have hu : v_c.eraseCyclicSets = u.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using he'
    obtain ⟨π_b, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hb, hty⟩ := hwf.crlContent hv
    obtain ⟨w, hw, hew⟩ := fwd hb
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets hew
    have hA := hagree.2 hr hw
    subst hA
    exact ⟨π_b, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hw,
      hty.of_eraseCyclicSets hu (Value.CmbSetsGrow.child (e := .loan) (hgrow.read hv hr) rfl rfl)⟩
  case mlToMb =>
    intro π_l vis ℓ α_l₀ α_l τ_f τs hr
    obtain ⟨v, hv, he⟩ := back hr
    have hv' := Value.eq_mutLoan_of_eraseCyclicSets he.symm
    subst hv'
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hb, hrel⟩ := hwf.mlToMb hv
    obtain ⟨w, hw, hew⟩ := fwd hb
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨u, rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hew
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, u, hw, hrel⟩
  case mbToMl =>
    intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨u, rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl, hrel⟩ := hwf.mbToMl hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    have hw' := Value.eq_mutLoan_of_eraseCyclicSets hew
    subst hw'
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hw, hrel⟩
  case cmlToCmb =>
    intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he.symm
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hty⟩ := hwf.cmlToCmb hv
    obtain ⟨w, hw, hew⟩ := fwd hb
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hew
    have hA := hagree.1 hr hw
    subst hA
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, u, hw, hty⟩
  case cmbToCml =>
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he.symm
    obtain ⟨π_l, vis, α, τ_f, τs, hl, hty⟩ := hwf.cmbToCml hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets hew
    have hA := hagree.1 hw hr
    subst hA
    exact ⟨π_l, vis, α, τ_f, τs, hw, hty⟩
  case rlToRb =>
    intro π_l res vis ℓ α₀ β₀ β_l α_l τ_p_l τ_f_l τ_s_l v_c hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨u, rfl, -⟩ := Value.eq_resLoan_of_eraseCyclicSets he.symm
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b₀, τ_f_b, τ_s_b, hb, h₁, h₂⟩ := hwf.rlToRb hv
    obtain ⟨w, hw, hew⟩ := fwd hb
    have hw' := Value.eq_resBorrow_of_eraseCyclicSets hew
    subst hw'
    exact ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b₀, τ_f_b, τ_s_b, hw, h₁, h₂⟩
  case rbToRl =>
    intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p_b τ_f_b_0 τ_f_b τ_s_b hr
    obtain ⟨v, hv, he⟩ := back hr
    have hv' := Value.eq_resBorrow_of_eraseCyclicSets he.symm
    subst hv'
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hl, h₁, h₂⟩ := hwf.rbToRl hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨u, rfl, -⟩ := Value.eq_resLoan_of_eraseCyclicSets hew
    exact ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, u, hw, h₁, h₂⟩
  case crlToCrb =>
    intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨v, hv, he⟩ := back hr
    have he' := he
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he.symm
    have hu : v_c.eraseCyclicSets = u.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using he'
    obtain ⟨π_b, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hb, hty, hsub⟩ := hwf.crlToCrb hv
    obtain ⟨w, hw, hew⟩ := fwd hb
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets hew
    have hA := hagree.2 hr hw
    subst hA
    exact ⟨π_b, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hw,
      hty.imp fun _ hp => ⟨hp.1.of_eraseCyclicSets hu
        (Value.CmbSetsGrow.child (e := .loan) (hgrow.read hv hr) rfl rfl), hp.2⟩, hsub⟩
  case crbToCrl =>
    intro π_b ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he.symm
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hl, hty, hsub⟩ := hwf.crbToCrl hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    have hew' := hew
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets hew
    have hu : u.eraseCyclicSets = v_c.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using hew'
    have hA := hagree.2 hw hr
    subst hA
    exact ⟨π_l, vis, β_l, τ_f_l, τ_s_l, u, hw,
      hty.imp fun _ hp => ⟨hp.1.of_eraseCyclicSets hu
        (Value.CmbSetsGrow.child (e := .loan) (hgrow.read hl hw) rfl rfl), hp.2⟩, hsub⟩
  case sbToSl =>
    intro π_b ℓ α₀ τ₀ α τ hr
    obtain ⟨v, hv, he⟩ := back hr
    have hv' := Value.eq_shrBorrow_of_eraseCyclicSets he.symm
    subst hv'
    obtain ⟨π_l, vis, β, v_l, hl, hle, U, hαU, hU, hss⟩ := hwf.sbToSl hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    have hew' := hew
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets hew
    refine ⟨π_l, vis, β, u, hw, hle, U, hαU, ?_,
      SharedSubtypeVTB.UpToSat.map hss (fun _ hs => hs.of_eraseCyclicSets hu) ?_
        (fun _ _ h => h.of_eraseCyclicSets hu)⟩
    · -- TODO(exadt-w1): the bounds of a shared loan's content along the erasure of the stored
      -- cyclic sets: `Value.BoundAt Ω U v_l` relocated to `Ω'` (the bounding shared loan and the
      -- jump targets of `Ω` have partners of equal erasure in `Ω'`, `fwd`; the logical read
      -- transports along `eraseCyclicSets`, `HiddenLogicalRead.transport`).
      sorry
    · exact fun _ hs => hs.of_eraseCyclicSets hu
  case symbolicAgreement =>
    intro π π' s vis vis' v_lit v'_lit hr hr'
    obtain ⟨v, hv, he⟩ := back hr
    obtain ⟨v', hv', he'⟩ := back hr'
    have h₁ := Value.eq_lit_of_eraseCyclicSets he.symm
    have h₂ := Value.eq_lit_of_eraseCyclicSets he'.symm
    subst h₁ h₂
    exact hwf.symbolicAgreement hv hv'
  case symbolicConditionalAgreement =>
    intro π π' s v_lit vis b c τ_i_0 τ hr hr'
    obtain ⟨v, hv, he⟩ := back hr
    obtain ⟨v', hv', he'⟩ := back hr'
    have h₁ := Value.eq_lit_of_eraseCyclicSets he.symm
    subst h₁
    simp only [Value.eraseCyclicSets] at he'
    obtain ⟨u, rfl, -⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he'.symm
    exact hwf.symbolicConditionalAgreement hv hv'
  case conditionalAgreement =>
    intro π π' s b b' c c' τ_i_0 τ τ'_i_0 τ' hr hr'
    obtain ⟨v, hv, he⟩ := back hr
    obtain ⟨v', hv', he'⟩ := back hr'
    simp only [Value.eraseCyclicSets] at he he'
    obtain ⟨u, rfl, -⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he.symm
    obtain ⟨u', rfl, -⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he'.symm
    exact hwf.conditionalAgreement hv hv'

/-- **Growing stored cyclic sets with covered members preserves `Env.WellFormed`.** -/
theorem Env.WellFormed.of_enlarge {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (heq : Env.CyclicSetsEq Ω Ω') (hagree : Ω'.CyclicSetsAgree)
    (hgrow : Env.CyclicSetsGrow Ω Ω') (hcov : Env.EnlargeCovered Γ Ω Ω') :
    Env.WellFormed D Δ Γ Ω' ad :=
  hwf.of_cyclicSetsEq heq hagree hgrow (Env.bindingsWf_of_enlarge hwf.bindingsWf heq hgrow hcov)

/-! ### Frozen lifetimes, closed cycles and droppability ignore stored sets -/

mutual
/-- Erasing stored cyclic sets commutes with erasing hidden-loan lifetimes. -/
theorem Value.eraseCyclicSets_eraseHidden :
    ∀ v : Value, v.eraseHiddenLoanLifetimes.eraseCyclicSets =
      v.eraseCyclicSets.eraseHiddenLoanLifetimes
  | .lit .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow ..
  | .cyclicResBorrow .. | .deadMutBorrow .. | .deadShrBorrow _ _ _
  | .bot none _ | .fnPtr .. => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets]
  | .var _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .tuple vs => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Values.eraseCyclicSets_eraseHidden vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .fakeMutLoan _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .shrLoan _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .activatedResLoan _ _ _ _ _ v ηs => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .box v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .ghost v _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .adt _ _ _ _ _ vs _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Values.eraseCyclicSets_eraseHidden vs]
  | .bot (some v) _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]

theorem Values.eraseCyclicSets_eraseHidden :
    ∀ vs : List Value, Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes vs) =
      Values.eraseHiddenLoanLifetimes (Values.eraseCyclicSets vs)
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseHiddenLoanLifetimes, Values.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v, Values.eraseCyclicSets_eraseHidden vs]
end

theorem Value.FrozenLifetimes.of_eraseCyclicSets {Γ : LftCtx} {v v' : Value}
    (h : v.FrozenLifetimes Γ) (he : v'.eraseCyclicSets = v.eraseCyclicSets) :
    v'.FrozenLifetimes Γ := by
  unfold Value.FrozenLifetimes at h ⊢
  rwa [Value.eraseCyclicSets_eraseHidden, he, ← Value.eraseCyclicSets_eraseHidden]

theorem Env.eraseCyclicSets_outFrames (Ω : Env) :
    Ω.eraseCyclicSets.outFrames = Ω.outFrames.eraseCyclicSets := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame =>
              simp only [Env.eraseCyclicSets, Env.outFrames, List.map_cons,
                List.dropWhile_cons]
              rfl
          | binding b v =>
              have h := congrArg Env.elems ih
              simp only [Env.eraseCyclicSets, Env.outFrames, List.map_cons,
                List.dropWhile_cons, ↓reduceIte] at h ⊢
              exact congrArg Env.mk h

/-- A binding of `Ω'` has a binding of `Ω` with the same binder and the same
    erasure, when `Ω` and `Ω'` are equal up to stored cyclic sets. -/
theorem Env.CyclicSetsEq.mem_bindings {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω')
    {p' : Binder × Value} (hp : p' ∈ Ω'.bindings) :
    ∃ v, (p'.1, v) ∈ Ω.bindings ∧ p'.2.eraseCyclicSets = v.eraseCyclicSets := by
  have hm : (p'.1, p'.2.eraseCyclicSets) ∈ Ω'.eraseCyclicSets.bindings := by
    rw [Env.eraseCyclicSets_bindings]
    exact List.mem_map.mpr ⟨p', hp, rfl⟩
  rw [← h, Env.eraseCyclicSets_bindings] at hm
  obtain ⟨⟨b, v⟩, hv, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  exact ⟨v, hv, he.symm⟩

theorem Env.OuterFramesFrozen.of_cyclicSetsEq {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFramesFrozen Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.OuterFramesFrozen Γ Ω' := by
  have hout : Env.CyclicSetsEq Ω.outFrames Ω'.outFrames := by
    unfold Env.CyclicSetsEq
    rw [← Env.eraseCyclicSets_outFrames, ← Env.eraseCyclicSets_outFrames, heq]
  intro p hp
  obtain ⟨v, hv, he⟩ := hout.mem_bindings hp
  exact (h _ hv).of_eraseCyclicSets he

theorem Env.AnonDroppable.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.AnonDroppable D Δ Γ Ω) (heq : Env.CyclicSetsEq Ω Ω')
    (hgrow : Env.CyclicSetsGrow Ω Ω') :
    Env.AnonDroppable D Δ Γ Ω' := by
  intro b v' hp hb
  obtain ⟨v, hv, he, hg⟩ := heq.mem_bindings_grow hgrow hp
  exact (h hv hb).of_eraseCyclicSets_root he hg

theorem Env.ClosedCycles.of_cyclicSetsEq {Ω Ω' : Env} (h : Env.ClosedCycles Ω)
    (heq : Env.CyclicSetsEq Ω Ω') (hagree : Ω'.CyclicSetsAgree) : Env.ClosedCycles Ω' := by
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he.symm
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpre⟩ := h.1 hv
    obtain ⟨w, hw, hew⟩ := EnvRead.cyclicSetsEq hb heq
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hew.symm
    have hA := hagree.1 hr hw
    subst hA
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, u, hw, hpre⟩
  case refine_2 =>
    intro π_b ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs hr
    obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he.symm
    obtain ⟨π_l, vis, β, τ_f, τs', v_c, hl, hpre⟩ := h.2 hv
    obtain ⟨w, hw, hew⟩ := EnvRead.cyclicSetsEq hl heq
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets hew.symm
    have hA := hagree.2 hw hr
    subst hA
    exact ⟨π_l, vis, β, τ_f, τs', u, hw, hpre⟩

/-! ### A direct enlargement step -/

/-- Reads after the two writes of a direct enlargement step, compared with the read
    at the same path before the step. -/
private theorem two_writes_cases {Ω Ω₁ Ω' : Env} {p₁ p₂ : Path} {o₁ n₁ o₂ n₂ : Value}
    (hr₁ : EnvRead Ω p₁ o₁) (hw₁ : EnvWrite Ω p₁ n₁ Ω₁)
    (hr₂ : EnvRead Ω₁ p₂ o₂) (hw₂ : EnvWrite Ω₁ p₂ n₂ Ω')
    (hc₁ : ∀ e, o₁.childAt e = n₁.childAt e) (he₁ : n₁.eraseCyclicSets = o₁.eraseCyclicSets)
    (hc₂ : ∀ e, o₂.childAt e = n₂.childAt e) (he₂ : n₂.eraseCyclicSets = o₂.eraseCyclicSets)
    {q : Path} {r r' : Value} (hr : EnvRead Ω q r) (hr' : EnvRead Ω' q r') :
    (q ≠ p₁ ∧ q ≠ p₂ ∧ r'.cycleHead = r.cycleHead) ∨
      (q = p₁ ∧ q ≠ p₂ ∧ r'.cycleHead = n₁.cycleHead ∧ r = o₁) ∨ (q = p₂ ∧ r' = n₂) := by
  obtain ⟨pos, P⟩ := q
  obtain ⟨v₁, hv₁, -, heq₂, hne₂⟩ := hw₂.read_back_sameChildren hr₂ hc₂ he₂ hr'
  obtain ⟨v, hv, -, heq₁, hne₁⟩ := hw₁.read_back_sameChildren hr₁ hc₁ he₁ hv₁
  have hvr : v = r := EnvRead.det hv hr
  subst hvr
  by_cases h₂ : (⟨pos, P⟩ : Path) = p₂
  case pos => exact Or.inr (Or.inr ⟨h₂, heq₂ h₂⟩)
  case neg =>
    by_cases h₁ : (⟨pos, P⟩ : Path) = p₁
    case pos =>
      refine Or.inr (Or.inl ⟨h₁, h₂, ?_, ?_⟩)
      case refine_1 => rw [hne₂ h₂, heq₁ h₁]
      case refine_2 =>
        subst h₁
        exact EnvRead.det hv hr₁
    case neg => exact Or.inl ⟨h₁, h₂, (hne₂ h₂).trans (hne₁ h₁)⟩

theorem Env.AllValidLifetimes.envWrite {Γ : LftCtx} {Ω Ω' : Env} {π : Path} {n : Value}
    (hal : Env.AllValidLifetimes Γ Ω) (hw : EnvWrite Ω π n Ω')
    (hn : n.AllValidLifetimes Γ) : Env.AllValidLifetimes Γ Ω' := by
  cases hw with
  | base hlook hwr hΩ =>
      subst hΩ
      intro p hp
      rcases Env.mem_bindings_update _ _ _ _ hp with hp | ⟨hv, w, hmem, hlook'⟩
      case inl => exact hal p hp
      case inr =>
        rw [hlook] at hlook'
        cases hlook'
        rw [hv]
        exact Value.AllValidLifetimes.write (hal _ hmem) hwr hn

section Step

variable {Γ : LftCtx} {Ω Ω₁ Ω' : Env}

/-- The facts a direct EnlargeCyclicSets-Mutable step provides. -/
theorem DirectEnlargeCyclicSets.mutable_facts {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c Α'_c : BC.LftSet} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value}
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hsub : Α_c ⊆ Α'_c)
    (hwb : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁)
    (hwl : EnvWrite Ω₁ π_l (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) Ω') :
    Env.CyclicSetsGrow Ω Ω' ∧
      ((∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
          some γ ∈ Ω.alphaAt Γ π_l ∧ BC.LftLive Γ γ) →
        Env.EnlargeCovered Γ Ω Ω') := by
  have hl₁ := hwb.enlargeMut_loan_read hb hl
  have cases := fun {q : Path} {r r' : Value} (hr : EnvRead Ω q r) (hr' : EnvRead Ω' q r') =>
    two_writes_cases hb hwb hl₁ hwl
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (by simp [Value.eraseCyclicSets])
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (by simp [Value.eraseCyclicSets]) hr hr'
  refine ⟨⟨?_, ?_⟩, fun hcov => ⟨?_, ?_⟩⟩
  case refine_1 =>
    intro q ℓ' A A' β' τ_p_0' τ_p' τ_c_0' τ_c' c c' hr hr'
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, hro⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2]
    case inr.inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      simp only [Value.cyclicMutBorrow.injEq] at hro
      rw [hh.2.2.2, hro.2.1]
      exact hsub
    case inr.inr => cases hro
  case refine_2 =>
    intro q vis' ℓ' A A' β₀ β' τ_f' τs' c c' hr hr'
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, -⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2]
    case inr.inl => simp [Value.cycleHead] at hh
    case inr.inr => cases hro
  case refine_3 =>
    intro q vis' ℓ' A A' α' τ_f' τs' hr hr' γ hγ
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, -⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2] at hγ
      exact Or.inl hγ
    case inr.inl => simp [Value.cycleHead] at hh
    case inr.inr =>
      simp only [Value.cyclicMutLoan.injEq] at hro
      have hA := hro.2.2.1
      subst hA
      have hr₀ := EnvRead.det (π := q.projs) (pos := q.pos) hr hl
      simp only [Value.cyclicMutLoan.injEq] at hr₀
      have hA₀ := hr₀.2.2.1
      subst hA₀
      by_cases hmem : some γ ∈ A
      case pos => exact Or.inl hmem
      case neg => exact Or.inr (hcov γ hγ hmem)
  case refine_4 =>
    intro q ℓ' A A' β₀ β' τ_f₀' τ_f' τ_p' τs' hr hr' γ hγ
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, -⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2] at hγ
      exact Or.inl hγ
    case inr.inl => simp [Value.cycleHead] at hh
    case inr.inr => cases hro

/-- The facts a direct EnlargeCyclicSets-Reserved step provides. -/
theorem DirectEnlargeCyclicSets.reserved_facts {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c Α'_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Value} {τ_s τ'_s : List BC.Value} {v_c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hsub : Α_c ⊆ Α'_c)
    (hwl : EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) Ω') :
    Env.CyclicSetsGrow Ω Ω' ∧
      ((∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
          some γ ∈ BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π_b) ∧ BC.LftLive Γ γ ∧
            PathElem.var ∉ π_b.projs) →
        Env.EnlargeCovered Γ Ω Ω') := by
  have hb₁ := hwl.enlargeRes_borrow_read hl hb
  have cases := fun {q : Path} {r r' : Value} (hr : EnvRead Ω q r) (hr' : EnvRead Ω' q r') =>
    two_writes_cases hl hwl hb₁ hwb
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (by simp [Value.eraseCyclicSets])
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (by simp [Value.eraseCyclicSets]) hr hr'
  refine ⟨⟨?_, ?_⟩, fun hcov => ⟨?_, ?_⟩⟩
  case refine_1 =>
    intro q ℓ' A A' β' τ_p_0' τ_p' τ_c_0' τ_c' c c' hr hr'
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, -⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2]
    case inr.inl => simp [Value.cycleHead] at hh
    case inr.inr => cases hro
  case refine_2 =>
    intro q vis' ℓ' A A' β₀' β' τ_f' τs' c c' hr hr'
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, hro⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2]
    case inr.inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      simp only [Value.cyclicResLoan.injEq] at hro
      rw [hh.2.2.2, hro.2.2.1]
      exact hsub
    case inr.inr => cases hro
  case refine_3 =>
    intro q vis' ℓ' A A' α' τ_f' τs' hr hr' γ hγ
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, -⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2] at hγ
      exact Or.inl hγ
    case inr.inl => simp [Value.cycleHead] at hh
    case inr.inr => cases hro
  case refine_4 =>
    intro q ℓ' A A' β₀' β' τ_f₀' τ_f' τ_p' τs' hr hr' γ hγ
    rcases cases hr hr' with ⟨-, -, hh⟩ | ⟨rfl, -, hh, -⟩ | ⟨rfl, hro⟩
    case inl =>
      simp only [Value.cycleHead, Option.some.injEq, Prod.mk.injEq] at hh
      rw [hh.2.2.2] at hγ
      exact Or.inl hγ
    case inr.inl => simp [Value.cycleHead] at hh
    case inr.inr =>
      simp only [Value.cyclicResBorrow.injEq] at hro
      obtain ⟨-, hA, hβ₀, -⟩ := hro
      subst hA hβ₀
      have hr₀ := EnvRead.det (π := q.projs) (pos := q.pos) hr hb
      simp only [Value.cyclicResBorrow.injEq] at hr₀
      have hA₀ := hr₀.2.1
      subst hA₀
      by_cases hmem : some γ ∈ A
      case pos => exact Or.inl hmem
      case neg => exact Or.inr (hcov γ hγ hmem)

theorem DirectEnlargeCyclicSets.cyclicSetsGrow (h : DirectEnlargeCyclicSets Γ Ω Ω') :
    Env.CyclicSetsGrow Ω Ω' := by
  cases h with
  | mutable hb hl hsub _ hwb hwl =>
      exact (DirectEnlargeCyclicSets.mutable_facts (Γ := Γ) hb hl hsub hwb hwl).1
  | reserved hl hb hsub _ hwl hwb =>
      exact (DirectEnlargeCyclicSets.reserved_facts (Γ := Γ) hl hb hsub hwl hwb).1

/-- A direct step keeps every stored lifetime valid: the new sets are valid by the
    rule's premise. -/
theorem DirectEnlargeCyclicSets.allValidLifetimes (h : DirectEnlargeCyclicSets Γ Ω Ω')
    (hal : Env.AllValidLifetimes Γ Ω) : Env.AllValidLifetimes Γ Ω' := by
  cases h with
  | mutable hb hl _ hvalid hwb hwl =>
      obtain ⟨hβ, -, hτp, hτc, hvc⟩ := hal.read hb
      have hal₁ := hal.envWrite hwb ⟨hβ, hvalid, hτp, hτc, hvc⟩
      obtain ⟨hα, -, hτf, hτs⟩ := hal₁.read (hwb.enlargeMut_loan_read hb hl)
      exact hal₁.envWrite hwl ⟨hα, hvalid, hτf, hτs⟩
  | reserved hl hb _ hvalid hwl hwb =>
      obtain ⟨hβ₀, hβ, -, hvc, hτf, hτs⟩ := hal.read hl
      have hal₁ := hal.envWrite hwl ⟨hβ₀, hβ, hvalid, hvc, hτf, hτs⟩
      obtain ⟨hβ₀', hβ_b, -, hτb, hτp, hτs'⟩ := hal₁.read (hwl.enlargeRes_borrow_read hl hb)
      exact hal₁.envWrite hwb ⟨hβ₀', hβ_b, hvalid, hτb, hτp, hτs'⟩

end Step

theorem Env.CyclicSetsGrow.refl (Ω : Env) : Env.CyclicSetsGrow Ω Ω := by
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro π ℓ A A' β τ_p_0 τ_p τ_c_0 τ_c c c' hr hr'
    obtain ⟨pos, P⟩ := π
    have he := EnvRead.det hr hr'
    simp only [Value.cyclicMutBorrow.injEq] at he
    rw [he.2.1]
  case refine_2 =>
    intro π vis ℓ A A' β₀ β τ_f τs c c' hr hr'
    obtain ⟨pos, P⟩ := π
    have he := EnvRead.det hr hr'
    simp only [Value.cyclicResLoan.injEq] at he
    rw [he.2.2.1]

theorem Env.CyclicSetsGrow.trans {Ω Ω₁ Ω₂ : Env} (h₁ : Env.CyclicSetsGrow Ω Ω₁)
    (h₂ : Env.CyclicSetsGrow Ω₁ Ω₂) (heq : Env.CyclicSetsEq Ω Ω₁) :
    Env.CyclicSetsGrow Ω Ω₂ := by
  refine ⟨?_, ?_⟩
  case refine_1 =>
    intro π ℓ A A' β τ_p_0 τ_p τ_c_0 τ_c c c' hr hr'
    obtain ⟨w, hw, he⟩ := EnvRead.cyclicSetsEq hr heq
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A₁, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he.symm
    exact (h₁.1 hr hw).trans (h₂.1 hw hr')
  case refine_2 =>
    intro π vis ℓ A A' β₀ β τ_f τs c c' hr hr'
    obtain ⟨w, hw, he⟩ := EnvRead.cyclicSetsEq hr heq
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A₁, u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he.symm
    exact (h₁.2 hr hw).trans (h₂.2 hw hr')

theorem EnlargeCyclicSets.cyclicSetsGrow {Γ : LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω') : Env.CyclicSetsGrow Ω Ω' := by
  induction h with
  | refl => exact Env.CyclicSetsGrow.refl _
  | tail hprev hstep ih =>
      exact ih.trans hstep.cyclicSetsGrow (EnlargeCyclicSets.cyclicSetsEq hprev)

theorem EnlargeCyclicSets.allValidLifetimes {Γ : LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω') (hal : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes Γ Ω' :=
  EnlargeCyclicSets.preserve (P := Env.AllValidLifetimes Γ)
    (fun hd hal => hd.allValidLifetimes hal) h hal

/-! ### Hidden lifetimes along `Env.CyclicSetsEq` -/

theorem Env.hiddenAdt_eraseCyclicSets (Ω : Env) : Ω.eraseCyclicSets.hiddenAdt = Ω.hiddenAdt := by
  simp only [Env.hiddenAdt, Env.eraseCyclicSets_bindings, List.foldl_map,
    Value.hiddenAdt_eraseCyclicSets]

theorem Env.hiddenOf_eraseCyclicSets (Ω : Env) : Ω.eraseCyclicSets.hiddenOf = Ω.hiddenOf := by
  have hv : ∀ v : Value, v.eraseCyclicSets.hiddenOf = v.hiddenOf := fun v => by
    simp only [Value.hiddenOf, Value.hiddenAdt_eraseCyclicSets, Value.retained_eraseCyclicSets]
  simp only [Env.hiddenOf, Env.eraseCyclicSets_bindings, List.foldl_map, hv]

private theorem EnvRead.adt_of_cyclicSetsEq {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω')
    {π : Path} {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    (hr : EnvRead Ω' π (.adt T n cons αs? τs vs ηs)) :
    ∃ us, EnvRead Ω π (.adt T n cons αs? τs us ηs) := by
  obtain ⟨v, hv, he⟩ := hr.cyclicSetsEq heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨us, rfl, -⟩ := Value.eq_adt_of_eraseCyclicSets he.symm
  exact ⟨us, hv⟩

/-- The stored contents and latest views of an environment equal to `Ω` up to its stored cyclic
    sets are those of `Ω`, up to the cyclic sets of the contents. -/
theorem StoredContentView.of_cyclicSetsEq {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω')
    {v_c : Value} {τ_l : BC.Value} (h : StoredContentView Ω' v_c τ_l) :
    ∃ u_c, StoredContentView Ω u_c τ_l ∧ u_c.eraseCyclicSets = v_c.eraseCyclicSets := by
  cases h with
  | virtualMutLoan hr hτ =>
    obtain ⟨w, hw, he⟩ := hr.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he.symm
    exact ⟨u, .virtualMutLoan hw hτ, hu⟩
  | mutLoan hr hr' hτ =>
    obtain ⟨w, hw, he⟩ := hr.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he
    have hl := Value.eq_mutLoan_of_eraseCyclicSets he.symm
    subst hl
    obtain ⟨w', hw', he'⟩ := hr'.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he'
    obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he'.symm
    exact ⟨u, .mutLoan hw hw' hτ, hu⟩
  | cyclicMutLoan hr hr' hτ =>
    obtain ⟨w, hw, he⟩ := hr.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨Α₁, rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he.symm
    obtain ⟨w', hw', he'⟩ := hr'.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he'
    obtain ⟨Α₂, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he'.symm
    simp only [Value.eraseCyclicSets, Value.cyclicMutBorrow.injEq] at he'
    exact ⟨u, .cyclicMutLoan hw hw' hτ, he'.2.2.2.2.2.2.2.symm⟩
  | resLoan hr hτ =>
    obtain ⟨w, hw, he⟩ := hr.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he.symm
    exact ⟨u, .resLoan hw hτ, hu⟩
  | resLoanResBorrow hr hr' hτ =>
    obtain ⟨w, hw, he⟩ := hr.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he.symm
    obtain ⟨w', hw', he'⟩ := hr'.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he'
    have hb := Value.eq_resBorrow_of_eraseCyclicSets he'.symm
    subst hb
    exact ⟨u, .resLoanResBorrow hw hw' hτ, hu⟩
  | cyclicResLoan hr hτ =>
    obtain ⟨w, hw, he⟩ := hr.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨Α₁, u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he.symm
    simp only [Value.eraseCyclicSets, Value.cyclicResLoan.injEq] at he
    exact ⟨u, .cyclicResLoan hw hτ, he.2.2.2.2.2.2.2.symm⟩
  | cyclicResLoanCyclicResBorrow hr hr' hτ =>
    obtain ⟨w, hw, he⟩ := hr.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨Α₁, u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he.symm
    simp only [Value.eraseCyclicSets, Value.cyclicResLoan.injEq] at he
    obtain ⟨w', hw', he'⟩ := hr'.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he'
    obtain ⟨Α₂, rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he'.symm
    exact ⟨u, .cyclicResLoanCyclicResBorrow hw hw' hτ, he.2.2.2.2.2.2.2.symm⟩
  | activatedResBorrow hr hτ =>
    obtain ⟨w, hw, he⟩ := hr.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he.symm
    exact ⟨u, .activatedResBorrow hw hτ, hu⟩

/-- `hidden_wf` only depends on the environment up to its stored cyclic sets. -/
theorem HiddenWf.of_cyclicSetsEq {D : BC.DeclCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : HiddenWf D Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') : HiddenWf D Γ Ω' := by
  obtain ⟨h₁, ⟨h₂, h₃, h₄⟩, h₅, h₆, h₇⟩ := h
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  case refine_7 =>
    intro v_c τ_l hv Pi_v Pi_t he res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f τ_r hr ht
    obtain ⟨u_c, hu, hue⟩ := hv.of_cyclicSetsEq heq
    have hr' := Read.eraseCyclicSets hr
    rw [← hue] at hr'
    obtain ⟨r, hr'', hre⟩ := Read.of_eraseCyclicSets hr'
    simp only [Value.eraseCyclicSets] at hre
    have hrb := Value.eq_resBorrow_of_eraseCyclicSets hre.symm
    subst hrb
    exact h₇ u_c τ_l hu Pi_v Pi_t he res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f τ_r hr'' ht
  case refine_1 =>
    intro π T n cons αs? τs vs ηs hr
    obtain ⟨us, hu⟩ := EnvRead.adt_of_cyclicSetsEq heq hr
    exact h₁ _ _ _ _ _ _ _ _ hu
  case refine_2 =>
    intro π T n cons αs? τs vs ηs hr
    obtain ⟨us, hu⟩ := EnvRead.adt_of_cyclicSetsEq heq hr
    exact h₂ _ _ _ _ _ _ _ _ hu
  case refine_3 =>
    intro π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne
    obtain ⟨us, hu⟩ := EnvRead.adt_of_cyclicSetsEq heq hr
    obtain ⟨us', hu'⟩ := EnvRead.adt_of_cyclicSetsEq heq hr'
    exact h₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hu' hne
  case refine_4 =>
    rw [← Env.hiddenOf_eraseCyclicSets, ← heq, Env.hiddenOf_eraseCyclicSets]
    exact h₄
  case refine_5 =>
    intro x w hmem
    have hm := List.mem_map_of_mem (f := fun p => (p.1, p.2.eraseCyclicSets)) hmem
    rw [← Env.eraseCyclicSets_bindings, ← heq, Env.eraseCyclicSets_bindings] at hm
    obtain ⟨⟨b, w₀⟩, hw₀, hp⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, he⟩ := hp
    rw [← Value.toBC_eq_of_eraseCyclicSets he]
    exact h₅ x w₀ hw₀
  case refine_6 =>
    intro π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
    obtain ⟨v, hv, he⟩ := hr.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he
    rw [Value.eq_resBorrow_of_eraseCyclicSets he.symm] at hv
    exact h₆ π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hv

/-- `shared_hidden_constraints` ignores the sets `Α_c` of the cyclic values. -/
theorem Value.sharedHiddenConstraints_eraseCyclicSets {Γ : LftCtx} :
    ∀ (m : BC.ExtSubtypeMode) (v : Value),
      Value.sharedHiddenConstraints Γ m v.eraseCyclicSets = Value.sharedHiddenConstraints Γ m v := by
  have key : ∀ n, ∀ (v : Value), sizeOf v < n → ∀ (m : BC.ExtSubtypeMode),
      Value.sharedHiddenConstraints Γ m v.eraseCyclicSets =
        Value.sharedHiddenConstraints Γ m v := by
    intro n
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
        intro v hv m
        by_cases hm : m = .sharedStrict
        · subst hm
          simp [Value.sharedHiddenConstraints]
        have hfold : ∀ (m' : BC.ExtSubtypeMode) (vs : List Value), sizeOf vs < sizeOf v →
            (Values.eraseCyclicSets vs).foldl
                (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ m' w) ∅ =
              vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ m' w) ∅ := by
          intro m' vs hvs
          rw [Values.eraseCyclicSets_eq_map, List.foldl_map]
          apply List.foldl_ext
          intro acc w hw
          have := List.sizeOf_lt_of_mem hw
          rw [ih w (by omega) m']
        cases v with
        | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
        | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | fnPtr =>
            simp [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
        | bot v_b τ =>
            cases v_b with
            | none => simp [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            | some w =>
                simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
                exact ih w (by simp at hv; omega) m
        | box w =>
            simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | fakeMutLoan α w =>
            simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | shrLoan vis ℓ α w =>
            simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | activatedResLoan α τ_p τ_c β τ_f w ηs =>
            simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | ghost w ηs =>
            simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | ifThenElse s b w τ_i_0 τ =>
            simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) _
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) _
        | tuple vs =>
            simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            exact hfold m vs (by simp)
        | adt T n cons αs? τs vs ηs =>
            match m, hm with
            | .sharedExists (some ρ), _ =>
                simp only [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
                rw [hfold _ vs (by simp; omega)]
            | .sharedExists none, _ => simp [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            | .regular, _ => simp [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
            | .fnptr, _ => simp [Value.eraseCyclicSets, Value.sharedHiddenConstraints]
  intro m v
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) m

/-- `shc_closed(Γ, Ω)` only depends on `Ω` up to its stored cyclic sets. -/
theorem ShcClosed.of_cyclicSetsEq {Γ : LftCtx} {Ω Ω' : Env}
    (h : ShcClosed Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') : ShcClosed Γ Ω' := by
  intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb hh hl c hc
  obtain ⟨b, hb', hbe⟩ := hb.cyclicSetsEq heq.symm
  simp only [Value.eraseCyclicSets] at hbe
  have hb₀ := Value.eq_shrBorrow_of_eraseCyclicSets hbe.symm
  subst hb₀
  obtain ⟨l, hl', hle⟩ := hl.cyclicSetsEq heq.symm
  simp only [Value.eraseCyclicSets] at hle
  obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets hle.symm
  rw [← Value.sharedHiddenConstraints_eraseCyclicSets, ← hu,
    Value.sharedHiddenConstraints_eraseCyclicSets] at hc
  exact h π_b ℓ α₀ τ₀ α τ π_l vis ρ u hb' hh hl' c hc

/-- `hidden_constraints_valid` only depends on the environment up to its stored
    cyclic sets. -/
theorem HiddenConstraintsValid.of_cyclicSetsEq {Γ : LftCtx} {Ω Ω' : Env}
    (h : HiddenConstraintsValid Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    HiddenConstraintsValid Γ Ω' := by
  intro c hc
  obtain ⟨π_l, vis, ℓ, ρ, v_l, v, hr, hle, ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hlog⟩ := h c hc
  obtain ⟨w, hw, he⟩ := hr.cyclicSetsEq heq
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he.symm
  have hseg : ∀ {a a' r : Value} {P : PathElems}, a.eraseCyclicSets = a'.eraseCyclicSets →
      Read a P r → HiddenPathConds Γ c.shorter a P →
      ∃ P' r', Read a' P' r' ∧ HiddenPathConds Γ c.shorter a' P' ∧
        r.eraseCyclicSets = r'.eraseCyclicSets := by
    intro a a' r P hR hread hP
    obtain ⟨hmb, hrl⟩ := hP
    obtain ⟨r', hr', hre⟩ := hread.cyclicSetsEq hR
    refine ⟨P, r', hr', ⟨?_, ?_⟩, hre⟩
    case refine_1 =>
      intro P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hb
      obtain ⟨r₁, hr₁, hre₁⟩ := hb.cyclicSetsEq hR.symm
      simp only [Value.eraseCyclicSets] at hre₁
      obtain ⟨u₁, rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hre₁.symm
      exact hmb P₁ P₂ ℓ' α₀ α τ_p_0 τ_p u₁ hP hr₁
    case refine_2 =>
      intro P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs' hP hb
      obtain ⟨r₁, hr₁, hre₁⟩ := hb.cyclicSetsEq hR.symm
      simp only [Value.eraseCyclicSets] at hre₁
      obtain ⟨u₁, rfl, -⟩ := Value.eq_resLoan_of_eraseCyclicSets hre₁.symm
      exact hrl P₁ P₂ res ℓ' α₀ α τ_p u₁ vis' β₀ β τ_f τs' hP hr₁
  have hcml : ∀ {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {w' : Value},
      (Value.cyclicMutLoan vis ℓ Α α τ_f τs).eraseCyclicSets = w'.eraseCyclicSets →
      ∃ vis' Α' α' τ_f' τs', w' = .cyclicMutLoan vis' ℓ Α' α' τ_f' τs' := by
    intro vis ℓ Α α τ_f τs w' hR
    simp only [Value.eraseCyclicSets] at hR
    obtain ⟨Α', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets hR.symm
    exact ⟨vis, Α', α, τ_f, τs, rfl⟩
  have hcmb : ∀ {π : Path} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ π' Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c',
        EnvRead Ω' π' (.cyclicMutBorrow ℓ Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c') ∧
        v_c.eraseCyclicSets = v_c'.eraseCyclicSets := by
    intro π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hb
    obtain ⟨b', hb', hbe⟩ := hb.cyclicSetsEq heq
    simp only [Value.eraseCyclicSets] at hbe
    obtain ⟨Α', u', rfl, hu'⟩ := Value.eq_cyclicMutBorrow_content_of_eraseCyclicSets hbe.symm
    exact ⟨π, Α', β, τ_p_0, τ_p, τ_c_0, τ_c, u', hb', hu'.symm⟩
  have hcrb : ∀ {ℓ : LoanId} {Α : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} {w' : Value},
      (Value.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs).eraseCyclicSets = w'.eraseCyclicSets →
      ∃ Α' β' τ_f_0' τ_f' τ_p' τs', w' = .cyclicResBorrow ℓ Α' (id β₀) β' τ_f_0' τ_f' τ_p' τs' := by
    intro ℓ Α β₀ β τ_f_0 τ_f τ_p τs w' hR
    simp only [Value.eraseCyclicSets] at hR
    obtain ⟨Α', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets hR.symm
    exact ⟨Α', β, τ_f_0, τ_f, τ_p, τs, rfl⟩
  have hcrl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
      ∃ π' vis' Α' β' τ_f' τs' v_c',
        EnvRead Ω' π' (.cyclicResLoan vis' ℓ Α' (id β₀) β' τ_f' τs' v_c') ∧
        v_c.eraseCyclicSets = v_c'.eraseCyclicSets := by
    intro π vis ℓ Α β₀ β τ_f τs v_c hl
    obtain ⟨l', hl', hle'⟩ := hl.cyclicSetsEq heq
    simp only [Value.eraseCyclicSets] at hle'
    obtain ⟨Α', u', rfl, hu'⟩ := Value.eq_cyclicResLoan_content_of_eraseCyclicSets hle'.symm
    exact ⟨π, vis, Α', β, τ_f, τs, u', hl', hu'.symm⟩
  obtain ⟨x, hx, hRx⟩ := hlog.transport id (fun a a' => a.eraseCyclicSets = a'.eraseCyclicSets)
    (fun a a' => a.eraseCyclicSets = a'.eraseCyclicSets)
    (fun _ h => h) hseg hcml hcmb hcrb hcrl hu.symm
  simp only [Value.eraseCyclicSets] at hRx
  obtain ⟨us, rfl, -⟩ := Value.eq_adt_of_eraseCyclicSets hRx.symm
  exact ⟨π_l, vis, ℓ, ρ, u, _, hw, hle, ⟨T, n, cons, αs?, τs, us, ηs, rfl, hη⟩, hx⟩

/-! ### Transporting `OuterSharedLoans` walks along an enlargement -/

/-- Lean-only: an `OuterSharedLoans` walk of `Ω` transports to an environment `Ω'` equal to
    `Ω` up to stored cyclic sets, whose stored sets only grew and whose cyclic pairs agree:
    from a larger starting index, it reaches the same path with a larger index (the
    accumulator only inserts, filters and restarts at the stored sets, all monotone). -/
theorem OuterSharedLoans.enlarge {Γ : LftCtx} {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω')
    (hgrow : Env.CyclicSetsGrow Ω Ω') (hagree : Ω'.CyclicSetsAgree)
    {Α Α' : BC.LftSet} {π π' : Path} {v : Value} {P : Projs}
    (h : OuterSharedLoans Γ Ω Α π v P Α' π') :
    ∀ {Α₂ : BC.LftSet} {w : Value}, Α ⊆ Α₂ → EnvRead Ω' π w →
      w.eraseCyclicSets = v.eraseCyclicSets →
      ∃ Α₂', OuterSharedLoans Γ Ω' Α₂ π w P Α₂' π' ∧ Α' ⊆ Α₂' := by
  induction h with
  | base hP =>
      intro Α₂ w hΑ _ _
      exact ⟨Α₂, .base hP, hΑ⟩
  | ifThenElse hv _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hΑ (hw.snoc (Read.ifThenElse rfl rfl (Read.base rfl rfl))) hu
      exact ⟨Α₂', .ifThenElse rfl hwalk, hsub⟩
  | derefBox hv hP _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hΑ (hw.snoc (Read.derefBox rfl rfl (Read.base rfl rfl))) hu
      exact ⟨Α₂', .derefBox rfl hP hwalk, hsub⟩
  | derefMutBorrow hv hP _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
      obtain ⟨Α₂', hwalk, hsub⟩ := ih (BC.LftSet.filterLe_mono hΑ)
        (hw.snoc (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))) hu
      exact ⟨Α₂', .derefMutBorrow rfl hP hwalk, hsub⟩
  | @enterSharedLoan Α _ _ _ _ _ vis _ α _ hv _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      have hΑ' : (if vis then insert α Α else Α) ⊆ (if vis then insert α Α₂ else Α₂) := by
        cases vis with
        | false => exact hΑ
        | true => exact Finset.insert_subset_insert _ hΑ
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hΑ' (hw.snoc (Read.shrLoan rfl rfl (Read.base rfl rfl))) hu
      exact ⟨Α₂', .enterSharedLoan rfl hwalk, hsub⟩
  | enterVirtualMutLoan hv _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hΑ (hw.snoc (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))) hu
      exact ⟨Α₂', .enterVirtualMutLoan rfl hwalk, hsub⟩
  | enterFakeMutLoan hv _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hΑ (hw.snoc (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))) hu
      exact ⟨Α₂', .enterFakeMutLoan rfl hwalk, hsub⟩
  | cyclicMutLoan hv hb _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨Α₁, rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he
      obtain ⟨x, hx, hxe⟩ := hb.cyclicSetsEq heq
      obtain ⟨Α_b, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hxe.symm
      have hA := hagree.1 hw hx
      subst hA
      have hgr := hgrow.1 hb hx
      simp only [Value.eraseCyclicSets, Value.cyclicMutBorrow.injEq] at hxe
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hgr (hx.snoc (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl)))
          hxe.2.2.2.2.2.2.2.symm
      exact ⟨Α₂', .cyclicMutLoan rfl hx hwalk, hsub⟩
  | cyclicResBorrow hv hP hl _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨Α₁, rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
      obtain ⟨x, hx, hxe⟩ := hl.cyclicSetsEq heq
      obtain ⟨Α_l, u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets hxe.symm
      have hA := hagree.2 hx hw
      subst hA
      have hgr := hgrow.2 hl hx
      simp only [Value.eraseCyclicSets, Value.cyclicResLoan.injEq] at hxe
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hgr (hx.snoc (Read.cyclicResLoan rfl rfl (Read.base rfl rfl)))
          hxe.2.2.2.2.2.2.2.symm
      exact ⟨Α₂', .cyclicResBorrow rfl hP hx hwalk, hsub⟩
  | enterVirtualBottom hv _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_bot_of_eraseCyclicSets he
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hΑ (hw.snoc (Read.bot rfl rfl (Read.base rfl rfl))) hu
      exact ⟨Α₂', .enterVirtualBottom rfl hwalk, hsub⟩
  | enterActivatedResBorrow hv _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hΑ (hw.snoc (Read.activatedResBorrow rfl rfl (Read.base rfl rfl))) hu
      exact ⟨Α₂', .enterActivatedResBorrow rfl hwalk, hsub⟩
  | enterResLoan hv _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
      obtain ⟨Α₂', hwalk, hsub⟩ := ih (BC.LftSet.filterLe_mono hΑ)
        (hw.snoc (Read.resLoan rfl rfl (Read.base rfl rfl))) hu
      exact ⟨Α₂', .enterResLoan rfl hwalk, hsub⟩
  | enterActivatedResLoan hv _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hΑ (hw.snoc (Read.activatedResLoan rfl rfl (Read.base rfl rfl))) hu
      exact ⟨Α₂', .enterActivatedResLoan rfl hwalk, hsub⟩
  | enterGhost hv _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨u, rfl, hu⟩ :=
        Value.eq_ghost_of_eraseCyclicSets (by simpa only [Value.eraseCyclicSets] using he)
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hΑ (hw.snoc (Read.ghost rfl rfl (Read.base rfl rfl))) hu
      exact ⟨Α₂', .enterGhost rfl hwalk, hsub⟩
  | fieldTuple hv hget hP _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he
      obtain ⟨u, hu, hue⟩ := Values.getElem?_eraseCyclicSets hus hget
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hΑ (hw.snoc (Read.fieldTuple rfl hu rfl (Read.base rfl rfl))) hue.symm
      exact ⟨Α₂', .fieldTuple rfl hu hP hwalk, hsub⟩
  | fieldAdt hv hget hP _ ih =>
      intro Α₂ w hΑ hw he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨u, hu, hue⟩ := Values.getElem?_eraseCyclicSets hus hget
      obtain ⟨Α₂', hwalk, hsub⟩ :=
        ih hΑ (hw.snoc (Read.fieldAdt rfl hu rfl (Read.base rfl rfl))) hue.symm
      exact ⟨Α₂', .fieldAdt rfl hu hP hwalk, hsub⟩

/-! ### Preservation of the invariants -/

/-- **`Γ ⊢ Ω ≈_cyclic Ω'` preserves `Env.WellFormedAndLive`**, provided the new
    members of every anchor's set are covered at that anchor in `Ω`
    (`Env.EnlargeCovered`). -/
theorem EnlargeCyclicSets.preserves_wellFormedAndLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {ad : Bool} (h : EnlargeCyclicSets Γ Ω Ω')
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) (hcov : Env.EnlargeCovered Γ Ω Ω') :
    Env.WellFormedAndLive D Δ Γ Ω' ad := by
  have heq := h.cyclicSetsEq
  have hagree := (h.readsBack_agree hwf.cyclicSetsAgree
    (fun h₁ h₂ h₃ h₄ => hwf.loanUnique h₁ h₂ h₃ h₄)
    (fun h₁ h₂ h₃ h₄ => hwf.borrowUnique h₁ h₂ h₃ h₄)).2
  exact
    { toWellFormed :=
        hwf.toWellFormed.of_enlarge heq hagree h.cyclicSetsGrow hcov
      allLive := h.allValidLifetimes hwf.allLive }

/-- **`Γ ⊢ Ω ≈_cyclic Ω'` preserves `cyclic_sets_covered`**, provided the new members are
    kept at their anchors (`Env.EnlargeCovered`). The anchor walk of a pair in `Ω'` is the
    canonical walk of `Env.alphaAt` in `Ω` (`Env.outerSharedLoans_alphaAt`), transported to
    `Ω'` (`OuterSharedLoans.enlarge`): the old anchor set is kept in that index
    (`OuterSharedLoans.kept_alphaAt`) and the new members are kept by hypothesis. A reserved
    anchor inside a type-variable payload received no new member, and its old walk is
    transported instead. -/
theorem CyclicSetsCovered.enlarge {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {ad : Bool} (hcsc : CyclicSetsCovered Γ Ω) (h : EnlargeCyclicSets Γ Ω Ω')
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) (hcov : Env.EnlargeCovered Γ Ω Ω') :
    CyclicSetsCovered Γ Ω' := by
  have heq := h.cyclicSetsEq
  have hgrow := h.cyclicSetsGrow
  have hwfΩ := hwf.toWellFormed
  have hD : D.WellFormed := hwfΩ.declsWf
  have hagreeΩ := hwfΩ.cyclicSetsAgree
  have hagree := (h.readsBack_agree hagreeΩ
    (fun h₁ h₂ h₃ h₄ => hwf.loanUnique h₁ h₂ h₃ h₄)
    (fun h₁ h₂ h₃ h₄ => hwf.borrowUnique h₁ h₂ h₃ h₄)).2
  have hkeep : ∀ {π_src : Path} {v_src : Value} {P_src : Projs} {Α_l : BC.LftSet}
      {π : Path}, EnvRead Ω π_src v_src → OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π →
      ∀ β ∈ Α_l, β ∈ Ω.alphaAt Γ π ∨ LftDead Γ β := fun hsrc hwalk =>
    hwalk.kept_alphaAt (BC.Ctx.Le.refl _) hsrc (fun _ hβ => absurd hβ (Finset.notMem_empty _))
  have htransport : ∀ {π_src : Path} {v_src : Value} {P_src : Projs} {Α_l : BC.LftSet}
      {π : Path}, EnvRead Ω π_src v_src → OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_l π →
      ∃ w_src Α', EnvRead Ω' π_src w_src ∧ OuterSharedLoans Γ Ω' ∅ π_src w_src P_src Α' π ∧
        Α_l ⊆ Α' := by
    intro π_src v_src P_src Α_l π hsrc hwalk
    obtain ⟨w, hw, hwe⟩ := hsrc.cyclicSetsEq heq
    obtain ⟨Α', hwalk', hsub⟩ := hwalk.enlarge heq hgrow hagree (subset_refl _) hw hwe.symm
    exact ⟨w, Α', hw, hwalk', hsub⟩
  constructor
  case left =>
    intro π_b ℓ Α_c' β τ_p_0 τ_p τ_c_0 τ_c v_c' π_l vis α τ_f τs hb' hl'
    obtain ⟨xb, hxb, hxbe⟩ := hb'.cyclicSetsEq heq.symm
    obtain ⟨Α_b, v_c, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hxbe.symm
    obtain ⟨xl, hxl, hxle⟩ := hl'.cyclicSetsEq heq.symm
    obtain ⟨Α_c, rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets hxle.symm
    have hA := hagreeΩ.1 hxl hxb
    subst hA
    obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hc⟩ :=
      hcsc.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hxb hxl
    rcases Env.outerSharedLoans_alphaAt hwfΩ.bindingsWf hwfΩ.cmbHasCml hxl with
      ⟨π₀, v₀, P₀, hsrc₀, hwalk₀⟩ | hfroz
    case inr => simp only [Value.FrozenValue, Value.Frozen] at hfroz
    case inl =>
      obtain ⟨w₀, Α', hw₀, hwalk', hsub⟩ := htransport hsrc₀ hwalk₀
      have hold := CyclicSetsCovered.clause_retarget hc (fun β hβ => by
        rcases hkeep hsrc hwalk β hβ with hk | hd
        case inl => exact Or.inl (hsub hk)
        case inr => exact Or.inr hd)
      refine ⟨π₀, w₀, P₀, Α', hw₀, hwalk', ?_⟩
      intro γ hγ
      cases γ with
      | none => exact Or.inl .empty
      | some g =>
          rcases hcov.1 hxl hl' g hγ with hm | ⟨hk, -⟩
          case inl => exact hold (some g) hm
          case inr => exact Or.inr (Or.inl (hsub hk))
  case right =>
    intro π_l vis ℓ Α_c' β₀ β τ_f τs v_c' π_b β_b τ_b_0 τ_b τ_p τs' hl' hb'
    obtain ⟨xl, hxl, hxle⟩ := hl'.cyclicSetsEq heq.symm
    obtain ⟨Α_c, v_c, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets hxle.symm
    obtain ⟨xb, hxb, hxbe⟩ := hb'.cyclicSetsEq heq.symm
    obtain ⟨Α_b, rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets hxbe.symm
    have hA := hagreeΩ.2 hxl hxb
    subst hA
    obtain ⟨π_src, v_src, P_src, Α_w, hsrc, hwalk, hc⟩ :=
      hcsc.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hxl hxb
    by_cases hvar : PathElem.var ∈ π_b.projs
    case pos =>
      obtain ⟨w, Α', hw, hwalk', hsub⟩ := htransport hsrc hwalk
      have hold := CyclicSetsCovered.clause_retarget hc (fun β hβ =>
        Or.inl (BC.LftSet.filterLe_mono hsub hβ))
      refine ⟨π_src, w, P_src, Α', hw, hwalk', ?_⟩
      intro γ hγ
      cases γ with
      | none => exact Or.inl .empty
      | some g =>
          rcases hcov.2 hxb hb' g hγ with hm | ⟨-, -, hnv⟩
          case inl => exact hold (some g) hm
          case inr => exact absurd hvar hnv
    case neg =>
      obtain ⟨π₀, v₀, P₀, hsrc₀, hwalk₀⟩ :=
        Env.outerSharedLoans_alphaAt_of_noVar hwfΩ.bindingsWf hwfΩ.cmbHasCml hxb hvar
      obtain ⟨w₀, Α', hw₀, hwalk', hsub⟩ := htransport hsrc₀ hwalk₀
      have hold := CyclicSetsCovered.clause_retarget hc (fun β hβ => by
        rcases BC.LftSet.filterLe_change (hkeep hsrc hwalk) β hβ with hk | hd
        case inl => exact Or.inl (BC.LftSet.filterLe_mono hsub hk)
        case inr => exact Or.inr hd)
      refine ⟨π₀, w₀, P₀, Α', hw₀, hwalk', ?_⟩
      intro γ hγ
      cases γ with
      | none => exact Or.inl .empty
      | some g =>
          rcases hcov.2 hxb hb' g hγ with hm | ⟨hk, -, -⟩
          case inl => exact hold (some g) hm
          case inr => exact Or.inr (Or.inl (BC.LftSet.filterLe_mono hsub hk))

/-- **`Γ ⊢ Ω ≈_cyclic Ω'` preserves the simulation invariant** and the BC view,
    provided the new members of every anchor's set are covered at that anchor in
    `Ω` (`Env.EnlargeCovered`). -/
theorem EnlargeCyclicSets.preserves_simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : EnlargeCyclicSets Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hcov : Env.EnlargeCovered Γ Ω Ω') :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc, hhwf, hhcv, hcsc, hshc⟩ := hinv
  have heq := h.cyclicSetsEq
  have hwf' : Env.WellFormedAndLive D Δ Γ Ω := hwf
  have hagree := (h.readsBack_agree hwf'.cyclicSetsAgree
    (fun h₁ h₂ h₃ h₄ => hwf'.loanUnique h₁ h₂ h₃ h₄)
    (fun h₁ h₂ h₃ h₄ => hwf'.borrowUnique h₁ h₂ h₃ h₄)).2
  have hclosed' : Env.ClosedCycles Ω := hclosed
  have hacyc' : Ω.BorrowDepAcyclic := hacyc
  refine ⟨⟨⟨?_, hanon.of_cyclicSetsEq heq h.cyclicSetsGrow, hfrozen.of_cyclicSetsEq heq⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    heq.toBC.symm⟩
  case refine_1 => exact h.preserves_wellFormedAndLive hwf' hcov
  case refine_2 => exact hclosed'.of_cyclicSetsEq heq hagree
  case refine_3 =>
    exact Env.BorrowBound.acyclic_of_origin
      (Env.BorrowBound.enlargeCyclicSets h (Env.borrowBound_self Ω)) hacyc'
  case refine_4 => exact hhwf.of_cyclicSetsEq heq
  case refine_5 => exact hhcv.of_cyclicSetsEq heq
  case refine_6 => exact hcsc.enlarge h hwf' hcov
  case refine_7 => exact hshc.of_cyclicSetsEq heq

/-- The direct-step form of `EnlargeCyclicSets.preserves_simInvariant`. -/
theorem DirectEnlargeCyclicSets.preserves_simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : DirectEnlargeCyclicSets Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hcov : Env.EnlargeCovered Γ Ω Ω') :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (EnlargeCyclicSets.single h).preserves_simInvariant hinv hcov

/-- The direct-step form of `EnlargeCyclicSets.preserves_wellFormedAndLive`. -/
theorem DirectEnlargeCyclicSets.preserves_wellFormedAndLive {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {ad : Bool}
    (h : DirectEnlargeCyclicSets Γ Ω Ω') (hwf : Env.WellFormedAndLive D Δ Γ Ω ad)
    (hcov : Env.EnlargeCovered Γ Ω Ω') : Env.WellFormedAndLive D Δ Γ Ω' ad :=
  (EnlargeCyclicSets.single h).preserves_wellFormedAndLive hwf hcov

/-- EnlargeCyclicSets-Mutable preserves the simulation invariant when every new
    member of the pair's set is a live member kept at the cyclic mutable loan (the
    anchor), i.e. of `Ω.alphaAt Γ π_l`. -/
theorem DirectEnlargeCyclicSets.mutable_preserves_simInvariant {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τ_s : List BC.Value} {v_c : Value}
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hsub : Α_c ⊆ Α'_c) (hvalid : ∀ γ ∈ Α'_c, BC.LftLiveOpt Γ γ)
    (hwb : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁)
    (hwl : EnvWrite Ω₁ π_l (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : ∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
      some γ ∈ Ω.alphaAt Γ π_l ∧ BC.LftLive Γ γ) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (DirectEnlargeCyclicSets.mutable hb hl hsub hvalid hwb hwl).preserves_simInvariant hinv
    ((DirectEnlargeCyclicSets.mutable_facts hb hl hsub hwb hwl).2 hcov)

/-- EnlargeCyclicSets-Reserved preserves the simulation invariant when every new
    member of the pair's set is a live member kept at the cyclic reserved borrow (the
    anchor), i.e. of `filterLe β₀ (Ω.alphaAt Γ π_b)`, the anchor not being inside a
    type-variable payload. -/
theorem DirectEnlargeCyclicSets.reserved_preserves_simInvariant {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Value} {τ_s τ'_s : List BC.Value} {v_c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hsub : Α_c ⊆ Α'_c) (hvalid : ∀ γ ∈ Α'_c, BC.LftLiveOpt Γ γ)
    (hwl : EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : ∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
      some γ ∈ BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π_b) ∧ BC.LftLive Γ γ ∧
        PathElem.var ∉ π_b.projs) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (DirectEnlargeCyclicSets.reserved hl hb hsub hvalid hwl hwb).preserves_simInvariant hinv
    ((DirectEnlargeCyclicSets.reserved_facts hl hb hsub hwl hwb).2 hcov)

end BorrowCheck.LLBCA

end

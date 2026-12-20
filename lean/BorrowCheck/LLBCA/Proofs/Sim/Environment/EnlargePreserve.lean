module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqCyc418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitBase
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PmbAnchorsHiddenEnlarge
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargeBack
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchCyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksV2Transport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.LLBCA.Proofs.WfCtxP1
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2OuterPerm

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

theorem Value.eq_lit_of_eraseCyclicSets {v : Value} {q : Option (SymbolicId × Bool)}
    {l : Literal} (h : v.eraseCyclicSets = .lit q l) : v = .lit q l := by
  match v, h with
  | .lit .., h => simpa only [Value.eraseCyclicSets] using h
  | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_fnPtr_of_eraseCyclicSets {v : Value} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : v.eraseCyclicSets = .fnPtr f τs τ_fn τ_fn_0) : v = .fnPtr f τs τ_fn τ_fn_0 := by
  cases v with
  | fnPtr => simpa only [Value.eraseCyclicSets] using h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.eraseCyclicSets] at h
      | some w => simp [Value.eraseCyclicSets] at h
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | ifThenElse | adt | variants =>
      simp [Value.eraseCyclicSets] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none => simp [Value.eraseCyclicSets] at h
      | some w => simp [Value.eraseCyclicSets] at h
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp [Value.eraseCyclicSets] at h
      | some w => simp [Value.eraseCyclicSets] at h

theorem Value.eq_mutLoan_of_eraseCyclicSets {v : Value} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.eraseCyclicSets = .mutLoan vis ℓ α₀ α τ_f τs) :
    v = .mutLoan vis ℓ α₀ α τ_f τs := by
  match v, h with
  | .mutLoan .., h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_resBorrow_of_eraseCyclicSets {v : Value} {res : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty}
    {τs : List BC.Ty}
    (h : v.eraseCyclicSets = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) :
    v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f := by
  match v, h with
  | .resBorrow .., h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_deadMutBorrow_of_eraseCyclicSets {v : Value} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (h : v.eraseCyclicSets = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none) :
    v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none := by
  match v, h with
  | .deadMutBorrow _ _ _ _ _ none, h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_deadShrBorrow_of_eraseCyclicSets {v : Value} {α : Option Lifetime}
    {τ₀ τ : BC.Ty} (h : v.eraseCyclicSets = .deadShrBorrow α τ₀ τ none) :
    v = .deadShrBorrow α τ₀ τ none := by
  match v, h with
  | .deadShrBorrow _ _ _ none, h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h
  | .deadMutBorrow _ _ _ _ _ none, h | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_botNone_of_eraseCyclicSets {v : Value} {τ : BC.Ty}
    (h : v.eraseCyclicSets = .bot none τ) : v = .bot none τ := by
  match v, h with
  | .bot none _, h => simpa only [Value.eraseCyclicSets] using h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_botOpt_of_eraseCyclicSets {v : Value} {τ : BC.Ty} {c : Option Value}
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

mutual
theorem Value.anchorsHidden_eraseCyclicSets :
    ∀ (v : Value), v.eraseCyclicSets.AnchorsHidden = v.AnchorsHidden
  | .var _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Values.anchorsHidden_eraseCyclicSets vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .fakeMutLoan _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .shrLoan _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .box v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Values.anchorsHidden_eraseCyclicSets vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden, Values.anchorsHidden_eraseCyclicSets vs]
  | .bot (some v) _ => by simp only [Value.eraseCyclicSets, Value.AnchorsHidden]
  | .cyclicMutLoan .. | .cyclicResBorrow .. | .bot none _ | .lit .. | .mutLoan .. | .shrBorrow ..
  | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none | .resBorrow .. | .fnPtr .. => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden]
  | .deadMutBorrow _ _ _ _ _ (some _) | .deadShrBorrow _ _ _ (some _) => by
      simp only [Value.eraseCyclicSets, Value.AnchorsHidden]

theorem Values.anchorsHidden_eraseCyclicSets :
    ∀ (vs : List Value), Values.AnchorsHidden (Values.eraseCyclicSets vs) = Values.AnchorsHidden vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseCyclicSets, Values.AnchorsHidden, Value.anchorsHidden_eraseCyclicSets v,
        Values.anchorsHidden_eraseCyclicSets vs]
end

/-! ### Forgettability ignores stored cyclic sets -/

private theorem Forgettable.of_eraseCyclicSets_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) :
    ∀ (v' : Value), v'.eraseCyclicSets = v.eraseCyclicSets →
      Forgettable D Δ Γ Α inside v' := by
  induction h with
  | fnPtr hv =>
      intro v' he
      subst hv
      exact .fnPtr (Value.eq_fnPtr_of_eraseCyclicSets he)
  | ifThenElse hv _ hτ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      exact .ifThenElse rfl (ih _ hu) hτ
  | var hv hf =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, -⟩ := Value.eq_var_of_eraseCyclicSets he
      exact .var rfl hf
  | lit hv =>
      intro v' he
      subst hv
      exact .lit (Value.eq_lit_of_eraseCyclicSets he)
  | deadMutBorrow hv hf =>
      intro v' he
      subst hv
      cases ‹Option Value› with
      | none =>
          obtain rfl := Value.eq_deadMutBorrow_of_eraseCyclicSets
            (by simpa only [Value.eraseCyclicSets] using he)
          exact .deadMutBorrow rfl hf
      | some c =>
          obtain ⟨u, rfl, -⟩ := Value.eq_deadMutBorrowSome_of_eraseCyclicSets
            (by simpa only [Value.eraseCyclicSets] using he)
          exact .deadMutBorrow rfl hf
  | mutLoan hv hf =>
      intro v' he
      subst hv
      exact .mutLoan (Value.eq_mutLoan_of_eraseCyclicSets he) hf
  | cyclicMutLoan hv hf =>
      intro v' he
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he
      exact .cyclicMutLoan rfl hf
  | cyclicMutBorrow hv hs _ ih =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
      simp only [Value.eraseCyclicSets, Value.cyclicMutBorrow.injEq, true_and] at he
      exact .cyclicMutBorrow rfl hs (ih _ he)
  | pinnedMutBorrow hv hs _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_pinnedMutBorrow_of_eraseCyclicSets he
      exact .pinnedMutBorrow rfl hs (ih _ hu)
  | virtualMutLoan hv hf _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoan rfl hf (ih _ hu)
  | fakeMutLoan hv hd _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoan rfl hd (ih _ hu)
  | shrLoan hv hcond _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      exact .shrLoan rfl hcond (ih _ hu)
  | shrBorrow hv =>
      intro v' he
      subst hv
      exact .shrBorrow (Value.eq_shrBorrow_of_eraseCyclicSets he)
  | deadShrBorrow hv =>
      intro v' he
      subst hv
      cases ‹Option Value› with
      | none =>
          obtain rfl := Value.eq_deadShrBorrow_of_eraseCyclicSets
            (by simpa only [Value.eraseCyclicSets] using he)
          exact .deadShrBorrow rfl
      | some c =>
          obtain ⟨u, rfl, -⟩ := Value.eq_deadShrBorrowSome_of_eraseCyclicSets
            (by simpa only [Value.eraseCyclicSets] using he)
          exact .deadShrBorrow rfl
  | resBorrow hv hf =>
      intro v' he
      subst hv
      exact .resBorrow (Value.eq_resBorrow_of_eraseCyclicSets he) hf
  | activatedResBorrow hv hf _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      exact .activatedResBorrow rfl hf (ih _ hu)
  | cyclicResBorrow hv hf =>
      intro v' he
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
      exact .cyclicResBorrow rfl hf
  | resLoan hv hs _ hf ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
      exact .resLoan rfl (by rwa [Value.toBC_eq_of_eraseCyclicSets hu]) (ih _ hu) hf
  | activatedResLoan hv hf _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      exact .activatedResLoan rfl hf (ih _ hu)
  | cyclicResLoan hv hf =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
      exact .cyclicResLoan rfl hf
  | box hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he
      exact .box rfl (ih _ hu)
  | bot hv =>
      intro v' he
      subst hv
      obtain ⟨c', rfl⟩ := Value.eq_botOpt_of_eraseCyclicSets he
      exact .bot rfl
  | tuple hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .tuple rfl (fun i hi => ih i (by omega) _ (hget i hi (by omega)))
  | mutBorrow hv hs _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
      exact .mutBorrow rfl (by rwa [Value.toBC_eq_of_eraseCyclicSets hu]) (ih _ hu)
  | adt hv hd hcons hlenτ hn hlenvs hfold hΓh _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .adt rfl hd hcons hlenτ hn (by omega) hfold hΓh
        (fun k hk => ih k (by omega) _ (hget k hk (by omega)))
  | variants hv _ hbc ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_variants_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .variants rfl (fun k hk => ih k (by omega) _ (hget k hk (by omega))) hbc

/-- `Γ, Α ⊢_inside v ≤ ⊥` only depends on `v` up to the stored cyclic sets. -/
theorem Forgettable.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v v' : Value}
    (h : Forgettable D Δ Γ Α inside v) (he : v'.eraseCyclicSets = v.eraseCyclicSets) :
    Forgettable D Δ Γ Α inside v' :=
  Forgettable.of_eraseCyclicSets_aux h v' he

theorem CompatType.of_eraseCyclicSets {D : BC.DeclCtx} {v v' : Value} {τ : BC.Ty}
    (h : CompatType D v τ) (he : v'.eraseCyclicSets = v.eraseCyclicSets) :
    CompatType D v' τ := by
  unfold CompatType at h ⊢
  rwa [Value.toBC_eq_of_eraseCyclicSets he]

theorem HasType.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v v' : Value} {τ : BC.Ty}
    (h : HasType D Δ Γ Α v τ) (he : v'.eraseCyclicSets = v.eraseCyclicSets) :
    HasType D Δ Γ Α v' τ := by
  unfold HasType at h ⊢
  rwa [Value.toBC_eq_of_eraseCyclicSets he]

/-! ### Shared subtyping ignores stored cyclic sets -/

private theorem SharedSubtypeVT.of_eraseCyclicSets_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} {τ : BC.Ty} (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ (v' : Value), v'.eraseCyclicSets = v.eraseCyclicSets → SharedSubtypeVT D Δ Γ v' τ := by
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
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
      exact .cyclicMutBorrow rfl hτ hα hpromise hcurrent
  | pinnedMutBorrow hv hτ hα hpromise _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_pinnedMutBorrow_of_eraseCyclicSets he
      exact .pinnedMutBorrow rfl hτ hα hpromise (ih _ hu)
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro v' he
      subst hv
      cases ‹Option Value› with
      | none =>
          obtain rfl := Value.eq_deadMutBorrow_of_eraseCyclicSets
            (by simpa only [Value.eraseCyclicSets] using he)
          exact .deadMutBorrow rfl hτ hα hpromise hcurrent
      | some c =>
          obtain ⟨u, rfl, -⟩ := Value.eq_deadMutBorrowSome_of_eraseCyclicSets
            (by simpa only [Value.eraseCyclicSets] using he)
          exact .deadMutBorrow rfl hτ hα hpromise hcurrent
  | shrBorrow hv hτ hα hshared =>
      intro v' he
      subst hv
      exact .shrBorrow (Value.eq_shrBorrow_of_eraseCyclicSets he) hτ hα hshared
  | @deadShrBorrow _ _ _ _ _ _ _ _ v? hv hτ hα hshared =>
      intro v' he
      subst hv
      cases ‹Option Value› with
      | none =>
          obtain rfl := Value.eq_deadShrBorrow_of_eraseCyclicSets
            (by simpa only [Value.eraseCyclicSets] using he)
          exact .deadShrBorrow rfl hτ hα hshared
      | some c =>
          obtain ⟨u, rfl, -⟩ := Value.eq_deadShrBorrowSome_of_eraseCyclicSets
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
  | deadMutBorrowEnter hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_deadMutBorrowSome_of_eraseCyclicSets he
      exact .deadMutBorrowEnter rfl (ih _ hu)
  | deadShrBorrowEnter hv _ ih =>
      intro v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_deadShrBorrowSome_of_eraseCyclicSets he
      exact .deadShrBorrowEnter rfl (ih _ hu)
  | mutBorrowDeadRight hτ hd hcompat =>
      intro v' he
      exact .mutBorrowDeadRight hτ hd (hcompat.of_eraseCyclicSets he)
  | shrBorrowDeadRight hτ hd hcompat =>
      intro v' he
      exact .shrBorrowDeadRight hτ hd (hcompat.of_eraseCyclicSets he)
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
  | adt hv hτ hd hlenα hlenτ hcompat hm hη hfield hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .adt rfl hτ hd hlenα hlenτ hcompat hm hη hfield (by omega)
        (fun k hk => ih k (by omega) _ (hget k hk (by omega)))
  | folded hv hne hs =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, -⟩ := Value.eq_adt_of_eraseCyclicSets he
      exact .folded rfl hne hs
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .cons rfl hτ hlenτ hcompat (by omega)
        (fun k hk => by
          have := ih k (by omega) _ (hget k hk (by omega))
          simpa using this)
  | variants hv hτ hd hlenτ hcompat hV' hlk hlen _ hσ hlenm hcm ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_variants_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .variants rfl hτ hd hlenτ hcompat hV' hlk (by omega)
        (fun k hk => ih k (by omega) _ (hget k hk (by omega))) hσ hlenm hcm
  | consVariants hv hτ hd hlenτ hcompat hV' hlk hlen _ hσ hlenm hcm ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .consVariants rfl hτ hd hlenτ hcompat hV' hlk (by omega)
        (fun k hk => ih k (by omega) _ (hget k hk (by omega))) hσ hlenm hcm
  | variantsAdt hv hτ hd hlenα hlenτ hcompat hn hex hσ hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_variants_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .variantsAdt rfl hτ hd hlenα hlenτ hcompat hn hex hσ (by omega)
        (fun k hk => ih k (by omega) _ (hget k hk (by omega)))
  | variantsCons hv hτ hlenτ hcompat hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_variants_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .variantsCons rfl hτ hlenτ hcompat (by omega)
        (fun k hk => ih k (by omega) _ (hget k hk (by omega)))

/-- Shared subtyping of an LLBCα value only depends on it up to the stored cyclic
    sets. -/
theorem SharedSubtypeVT.of_eraseCyclicSets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} {τ : BC.Ty} (h : SharedSubtypeVT D Δ Γ v τ)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) : SharedSubtypeVT D Δ Γ v' τ :=
  SharedSubtypeVT.of_eraseCyclicSets_aux h v' he

/-! ### Well-formedness after growing stored cyclic sets -/

/-- The stored cyclic sets of `v'` grow those of `v` at the same paths, and every
    new member of the set of a cyclic mutable loan or cyclic reserved borrow (the
    pair's *anchor*, where `Value.WellFormed` checks coverage) is covered at the
    index `Value.alphaAt` reaches at that anchor in `v`. -/
def Value.EnlargeHyps (Γ : LftCtx) (Α : BC.LftSet) (v v' : Value) : Prop :=
  (∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {A A' : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
    Read v P (.cyclicMutLoan vis ℓ A α τ_f τs) →
    Read v' P (.cyclicMutLoan vis ℓ A' α τ_f τs) →
    ∀ γ, some γ ∈ A' → some γ ∈ A ∨
      ∃ x ∈ Value.alphaAt Γ Α v P, LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) ∧
  (∀ {P : PathElems} {ℓ : LoanId} {A A' : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {c c' : Value},
    Read v P (.cyclicMutBorrow ℓ A β τ_p_0 τ_p τ_c_0 τ_c c) →
    Read v' P (.cyclicMutBorrow ℓ A' β τ_p_0 τ_p τ_c_0 τ_c c') → A ⊆ A') ∧
  (∀ {P : PathElems} {ℓ : LoanId} {A A' : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty},
    Read v P (.cyclicResBorrow ℓ A β₀ β τ_f_0 τ_f τ_p τs) →
    Read v' P (.cyclicResBorrow ℓ A' β₀ β τ_f_0 τ_f τ_p τs) →
    ∀ γ, some γ ∈ A' → some γ ∈ A ∨
      ∃ x ∈ BC.LftSet.filterLe Γ (some β₀) (Value.alphaAt Γ Α v P),
        LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) ∧
  (∀ {P : PathElems} {vis : Bool} {ℓ : LoanId} {A A' : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty} {c c' : Value},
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
        obtain ⟨τ, hτ, hwfc, hty, hfr, hbc, hforget, hcopy⟩ := hwf
        exact ⟨τ, hτ, ih hcs hwfc hu.symm (hh.child (e := .var) rfl rfl (fun _ => rfl)),
          hty.of_eraseCyclicSets hu.symm, hfr.of_eraseCyclicSets hu.symm, hbc,
          fun hf => (hforget hf).of_eraseCyclicSets hu.symm, hcopy⟩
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
    | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c oc =>
        cases oc with
        | none =>
            simp only [Value.eraseCyclicSets] at he
            rw [Value.eq_deadMutBorrow_of_eraseCyclicSets he]
            exact hwf
        | some c =>
            simp only [Value.eraseCyclicSets] at he
            obtain ⟨u, rfl, hu⟩ := Value.eq_deadMutBorrowSome_of_eraseCyclicSets he
            have hcs : sizeOf c < n := by
              simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
              omega
            obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hforget, hcompat, hwfc⟩ := hwf
            exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hforget.of_eraseCyclicSets hu,
              hcompat.of_eraseCyclicSets hu,
              ih hcs hwfc hu (hh.child (e := .bot) rfl rfl (fun _ => rfl))⟩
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
        exact ⟨hcompat, hdead, hty.of_eraseCyclicSets hu,
          (ih hcs hwfc hu (hh.child (e := .cycle) rfl rfl (fun _ => rfl))).mono_alpha hsub,
          hbp, hbc⟩
    | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_pinnedMutBorrow_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.pinnedMutBorrow.sizeOf_spec] at hsize; omega
        obtain ⟨hsub, hcompat, hty, hwfc, hbp, hbc⟩ := hwf
        exact ⟨hsub, hcompat, hty.of_eraseCyclicSets hu,
          ih hcs hwfc hu (hh.child (e := .deref) rfl rfl (fun _ => rfl)), hbp, hbc⟩
    | virtualMutLoan α₀ α c τ_f τs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.virtualMutLoan.sizeOf_spec] at hsize; omega
        obtain ⟨hwfc, hle, hty, hseq, hforget, hbf, hbs⟩ := hwf
        exact ⟨ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl)), hle,
          hty.of_eraseCyclicSets hu, hseq, hforget.of_eraseCyclicSets hu, hbf, hbs⟩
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
    | deadShrBorrow α τ₀ τ oc =>
        cases oc with
        | none =>
            simp only [Value.eraseCyclicSets] at he
            rw [Value.eq_deadShrBorrow_of_eraseCyclicSets he]
            exact hwf
        | some c =>
            simp only [Value.eraseCyclicSets] at he
            obtain ⟨u, rfl, hu⟩ := Value.eq_deadShrBorrowSome_of_eraseCyclicSets he
            have hcs : sizeOf c < n := by
              simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
              omega
            obtain ⟨h₁, h₂, h₃, h₄, hforget, hcompat, hwfc⟩ := hwf
            exact ⟨h₁, h₂, h₃, h₄, hforget.of_eraseCyclicSets hu,
              hcompat.of_eraseCyclicSets hu,
              ih hcs hwfc hu (hh.child (e := .bot) rfl rfl (fun _ => rfl))⟩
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
          hty.of_eraseCyclicSets hu⟩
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
        exact ⟨hdead, hty.of_eraseCyclicSets hu, hforget.of_eraseCyclicSets hu⟩
    | activatedResLoan α τ_p τ_c β τ_f c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by
          simp only [Value.activatedResLoan.sizeOf_spec] at hsize; omega
        obtain ⟨hdead, hbc, hwfc, hty⟩ := hwf
        exact ⟨hdead, hbc, ih hcs hwfc hu (hh.child (e := .loan) rfl rfl (fun _ => rfl)),
          hty.of_eraseCyclicSets hu⟩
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
          hforget.of_eraseCyclicSets hu, hbf, hbs⟩
    | box c =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he
        have hcs : sizeOf c < n := by simp only [Value.box.sizeOf_spec] at hsize; omega
        exact ih (v' := u) hcs hwf hu (hh.child (e := .deref) rfl rfl (fun _ => rfl))
    | adt T k cons αs τs vs ηs ζ φ =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
        obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
        obtain ⟨T_d, hd, hcons, hα, hτ, hk, hc₁, hc₂, hl, hcompat, hty, hwfs, hbs⟩ := hwf
        refine ⟨T_d, hd, hcons, hα, hτ, hk, hc₁, hc₂, by omega,
          fun i hi hi' => ?_, fun hc i hi hi' => ?_, ?_, hbs⟩
        · exact (hcompat i (by omega) hi').of_eraseCyclicSets (hget i hi (by omega))
        · exact (hty hc i (by omega) hi').of_eraseCyclicSets (hget i hi (by omega))
        · refine Values.WellFormed.of_getElem (fun i hi => ?_)
          have hi' : i < vs.length := by omega
          have hcs : sizeOf vs[i] < n := by
            have := List.sizeOf_lt_of_mem (List.getElem_mem hi')
            simp only [Value.adt.sizeOf_spec] at hsize
            omega
          refine ih hcs (Values.WellFormed.get hwfs i hi') (hget i hi hi')
            (hh.child (e := .field i) (by simp [Value.childAt, List.getElem?_eq_getElem hi'])
              (by simp [Value.childAt, List.getElem?_eq_getElem hi]) (fun P => ?_))
          simp only [Value.alphaAt, List.getElem?_eq_getElem hi']
    | variants T k τs vs V =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨us, rfl, hus⟩ := Value.eq_variants_of_eraseCyclicSets he
        obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
        obtain ⟨hVk, ⟨T_d, hd, hk, hbc, hfields⟩, hwfs⟩ := hwf
        refine ⟨hVk, ⟨T_d, hd, hk, hbc, fun τf hτf => ?_⟩, ?_⟩
        case refine_1 =>
          obtain ⟨hl, hcompat⟩ := hfields τf hτf
          refine ⟨by omega, fun i hi hi' => ?_⟩
          exact (hcompat i (by omega) hi').of_eraseCyclicSets (hget i hi (by omega))
        case refine_2 =>
          refine Values.WellFormed.of_getElem (fun i hi => ?_)
          have hi' : i < vs.length := by omega
          have hcs : sizeOf vs[i] < n := by
            have := List.sizeOf_lt_of_mem (List.getElem_mem hi')
            simp only [Value.variants.sizeOf_spec] at hsize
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
            exact ⟨hforget.of_eraseCyclicSets hu, hcompat.of_eraseCyclicSets hu,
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
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {c c' : Value},
    EnvRead Ω π (.cyclicMutBorrow ℓ A β τ_p_0 τ_p τ_c_0 τ_c c) →
    EnvRead Ω' π (.cyclicMutBorrow ℓ A' β τ_p_0 τ_p τ_c_0 τ_c c') → A ⊆ A') ∧
  (∀ {π : Path} {vis : Bool} {ℓ : LoanId} {A A' : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty} {c c' : Value},
    EnvRead Ω π (.cyclicResLoan vis ℓ A β₀ β τ_f τs c) →
    EnvRead Ω' π (.cyclicResLoan vis ℓ A' β₀ β τ_f τs c') → A ⊆ A')

/-- **Coverage of the new members at the anchors.** Every member of the set stored in
    a cyclic mutable loan (resp. cyclic reserved borrow) of `Ω'` that is not already
    stored at the same path in `Ω` lies below a live member of the index at which
    `Value.WellFormed` reaches that anchor in `Ω`, `Ω.alphaAt Γ π` (resp. its
    `filterLe β₀`): exactly the coverage conjunct of `Value.WellFormed`, for the
    new members only and in its live form. -/
def Env.EnlargeCovered (Γ : LftCtx) (Ω Ω' : Env) : Prop :=
  (∀ {π : Path} {vis : Bool} {ℓ : LoanId} {A A' : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
    EnvRead Ω π (.cyclicMutLoan vis ℓ A α τ_f τs) →
    EnvRead Ω' π (.cyclicMutLoan vis ℓ A' α τ_f τs) →
    ∀ γ, some γ ∈ A' → some γ ∈ A ∨
      ∃ x ∈ Ω.alphaAt Γ π, LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) ∧
  (∀ {π : Path} {ℓ : LoanId} {A A' : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty},
    EnvRead Ω π (.cyclicResBorrow ℓ A β₀ β τ_f_0 τ_f τ_p τs) →
    EnvRead Ω' π (.cyclicResBorrow ℓ A' β₀ β τ_f_0 τ_f τ_p τs) →
    ∀ γ, some γ ∈ A' → some γ ∈ A ∨
      ∃ x ∈ BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π),
        LftLe Γ (some γ) x ∧ ¬ LftDead Γ x)

/-- The coverage grows along a weakening of the context with the same live lifetimes. -/
theorem Env.EnlargeCovered.mono {Ξ Ξ' : LftCtx} {Ω Ω' : Env} (h : BC.Ctx.Le Ξ Ξ')
    (hl : ∀ x, x ∈ Ξ.live ↔ x ∈ Ξ'.live) (hc : Env.EnlargeCovered Ξ Ω Ω') :
    Env.EnlargeCovered Ξ' Ω Ω' := by
  have hsub : Ξ.live ⊆ Ξ'.live := fun x hx => (hl x).1 hx
  have hdead : ∀ {x : Option Lifetime}, ¬ LftDead Ξ x → ¬ LftDead Ξ' x := fun hnd hd => hnd (by
    cases hd with
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
    | dead hdeq hn => cases hdeq; exact .dead rfl fun hx => hn ((hl _).1 hx))
  refine ⟨fun hr hr' γ hγ => (hc.1 hr hr' γ hγ).imp_right ?_,
    fun hr hr' γ hγ => (hc.2 hr hr' γ hγ).imp_right ?_⟩
  · rintro ⟨x, hx, hle, hnd⟩
    exact ⟨x, Env.alphaAt_mono_ctx h hsub Ω _ hx, h.lftLe hle, hdead hnd⟩
  · rintro ⟨x, hx, hle, hnd⟩
    exact ⟨x, BC.LftSet.filterLe_mono_ctx h hsub _ (Env.alphaAt_mono_ctx h hsub Ω _) hx,
      h.lftLe hle, hdead hnd⟩

/-- A set `Α'` covers the live members of `Α` from `Γ` in `Γ ∪ {X, ∅}`. -/
def LftSet.CoversExtend (Γ : LftCtx) (X : List Lifetime) (Α Α' : BC.LftSet) : Prop :=
  ∀ γ, some γ ∈ Α → BC.LftLive Γ γ →
    ∃ x ∈ Α', LftLe (Γ.extend X []) (some γ) x ∧ ¬ LftDead (Γ.extend X []) x

theorem LftSet.CoversExtend.self {Γ : LftCtx} {X : List Lifetime} (Α : BC.LftSet) :
    LftSet.CoversExtend Γ X Α Α := fun γ hγ hl =>
  ⟨some γ, hγ, LftLe.reflOld rfl,
    fun hd => hd.not_live ((BC.LftCtx.extend_nil_live Γ X γ).2 (Or.inl hl))⟩

theorem LftSet.CoversExtend.filterLe {Γ : LftCtx} {X : List Lifetime}
    (hX : ∀ x ∈ X, x ∉ Γ.live) {Α Α' : BC.LftSet} (h : LftSet.CoversExtend Γ X Α Α')
    (a : Lifetime) :
    LftSet.CoversExtend Γ X (BC.LftSet.filterLe Γ (some a) Α)
      (BC.LftSet.filterLe (Γ.extend X []) (some a) Α') := by
  intro g hg hl
  have hlX : ∀ b, some g = some b → b ∉ X := by
    rintro b ⟨⟩ hb
    exact hX _ hb hl
  have hlH : BC.LftLive (Γ.extend X []) g := (BC.LftCtx.extend_nil_live Γ X g).2 (Or.inl hl)
  obtain ⟨-, hle, β, hβ, hgβ⟩ := BC.LftSet.mem_filterLe.mp hg
  obtain ⟨b, rfl, hb⟩ := hgβ.live_right g rfl hl
  obtain ⟨x, hx, hbx, hxd⟩ := h b hβ hb
  refine ⟨some g, BC.LftSet.mem_filterLe.mpr ⟨hlH, BC.LftLe.extend_nil hX hle hlX, x, hx,
    LftLe.trans (BC.LftLe.extend_nil hX hgβ hlX) hbx⟩, LftLe.reflOld rfl, fun hd => hd.not_live hlH⟩

theorem LftSet.CoversExtend.insert {Γ : LftCtx} {X : List Lifetime} {Α Α' : BC.LftSet}
    (h : LftSet.CoversExtend Γ X Α Α') (α : Option Lifetime) :
    LftSet.CoversExtend Γ X (Insert.insert α Α) (Insert.insert α Α') := by
  intro g hg hl
  rcases Finset.mem_insert.mp hg with rfl | hg
  · exact ⟨some g, Finset.mem_insert_self _ _, LftLe.reflOld rfl,
      fun hd => hd.not_live ((BC.LftCtx.extend_nil_live Γ X g).2 (Or.inl hl))⟩
  · obtain ⟨x, hx, hle, hd⟩ := h g hg hl
    exact ⟨x, Finset.mem_insert_of_mem hx, hle, hd⟩

/-- The enclosing shared-loan lifetimes computed in `Γ ∪ {X, ∅}` cover those computed in
    `Γ` at their live members, when the hidden lifetimes `X` are not live in `Γ`. -/
theorem Value.alphaAt_coversExtend {Γ : LftCtx} {X : List Lifetime}
    (hX : ∀ x ∈ X, x ∉ Γ.live) :
    ∀ (P : PathElems) (v : Value) (Α Α' : BC.LftSet), LftSet.CoversExtend Γ X Α Α' →
      LftSet.CoversExtend Γ X (Value.alphaAt Γ Α v P)
        (Value.alphaAt (Γ.extend X []) Α' v P) := by
  intro P v Α
  induction Α, v, P using Value.alphaAt.induct (Γ := Γ)
  case case1 => intro Α' h; simpa only [Value.alphaAt] using h
  case case2 ih => intro Α' h; simpa only [Value.alphaAt] using ih Α' h
  case case3 ih => intro Α' h; simpa only [Value.alphaAt] using ih Α' h
  case case4 ih => intro Α' h; simpa only [Value.alphaAt] using ih Α' h
  case case5 α₀ _ _ _ _ _ ih =>
    intro Α' h
    simpa only [Value.alphaAt] using ih _ (h.filterLe hX α₀)
  case case6 ih =>
    intro Α' h
    simpa only [Value.alphaAt] using ih _ (h.filterLe hX _)
  case case7 Α_c _ _ _ _ _ _ _ ih =>
    intro Α' _
    simpa only [Value.alphaAt] using ih _ (LftSet.CoversExtend.self Α_c)
  case case8 ih => intro Α' h; simpa only [Value.alphaAt] using ih Α' h
  case case9 ih => intro Α' h; simpa only [Value.alphaAt] using ih Α' h
  case case10 ih => intro Α' h; simpa only [Value.alphaAt] using ih Α' h
  case case11 ih => intro Α' h; simpa only [Value.alphaAt] using ih Α' h
  case case12 ih => intro Α' h; simpa only [Value.alphaAt] using ih Α' h
  case case13 α₀ _ _ _ _ _ _ _ _ _ ih =>
    intro Α' h
    simpa only [Value.alphaAt] using ih _ (h.filterLe hX α₀)
  case case14 ih => intro Α' h; simpa only [Value.alphaAt] using ih Α' h
  case case15 ih => intro Α' h; simpa only [Value.alphaAt] using ih Α' h
  case case16 Α_c _ _ _ _ _ _ ih =>
    intro Α' _
    simpa only [Value.alphaAt] using ih _ (LftSet.CoversExtend.self Α_c)
  case case17 Α vis _ α _ _ ih =>
    intro Α' h
    simp only [Value.alphaAt]
    cases vis with
    | true => simpa using ih _ (h.insert α)
    | false => simpa using ih _ h
  case case18 hv ih => intro Α' h; simpa only [Value.alphaAt, hv] using ih Α' h
  case case19 hv => intro Α' h; simpa only [Value.alphaAt, hv] using h
  case case20 hv ih => intro Α' h; simpa only [Value.alphaAt, hv] using ih Α' h
  case case21 hv => intro Α' h; simpa only [Value.alphaAt, hv] using h
  case case22 hv ih => intro Α' h; simpa only [Value.alphaAt, hv] using ih Α' h
  case case23 hv => intro Α' h; simpa only [Value.alphaAt, hv] using h
  case case24 =>
    rename_i P Α v h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀
    intro Α' h
    rw [Value.alphaAt.eq_21 Γ Α v P h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇
        h₁₈ h₁₉ h₂₀,
      Value.alphaAt.eq_21 _ Α' v P h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇
        h₁₈ h₁₉ h₂₀]
    exact h

theorem Env.alphaAt_coversExtend {Γ : LftCtx} {X : List Lifetime}
    (hX : ∀ x ∈ X, x ∉ Γ.live) (Ω : Env) (π : Path) :
    LftSet.CoversExtend Γ X (Ω.alphaAt Γ π) (Ω.alphaAt (Γ.extend X []) π) := by
  unfold Env.alphaAt
  cases Ω.lookup π.pos with
  | none => intro γ hγ; simp at hγ
  | some v =>
      exact Value.alphaAt_coversExtend hX π.projs v ∅ ∅ (fun γ hγ => by simp at hγ)

/-- A live lifetime of `Γ` covered in `Γ` by `Α` is covered in `Γ ∪ {X, ∅}` by `Α'`. -/
theorem LftSet.CoversExtend.cover {Γ : LftCtx} {X : List Lifetime}
    (hX : ∀ x ∈ X, x ∉ Γ.live) {Α Α' : BC.LftSet} (h : LftSet.CoversExtend Γ X Α Α')
    {γ : Lifetime} (hγ : BC.LftLive Γ γ)
    (hc : ∃ x ∈ Α, LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) :
    ∃ x ∈ Α', LftLe (Γ.extend X []) (some γ) x ∧ ¬ LftDead (Γ.extend X []) x := by
  obtain ⟨x, hx, hle, -⟩ := hc
  obtain ⟨b, rfl, hb⟩ := hle.live_right γ rfl hγ
  obtain ⟨x', hx', hbx', hnd'⟩ := h b hx hb
  have hγX : ∀ a, some γ = some a → a ∉ X := by
    rintro a ⟨⟩ ha
    exact hX _ ha hγ
  exact ⟨x', hx', LftLe.trans (BC.LftLe.extend_nil hX hle hγX) hbx', hnd'⟩

theorem Env.enlargeHyps_of_lookup {Γ : LftCtx} {Ω Ω' : Env}
    (hgrow : Env.CyclicSetsGrow Ω Ω') (hcov : Env.EnlargeCovered Γ Ω Ω')
    {i : Nat} {v v' : Value} (hl : Ω.lookup i = some v) (hl' : Ω'.lookup i = some v') :
    Value.EnlargeHyps Γ ∅ v v' := by
  have hα : ∀ P, Ω.alphaAt Γ ⟨i, P⟩ = Value.alphaAt Γ ∅ v P := by
    intro P
    simp only [Env.alphaAt, hl]
  refine ⟨?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro P vis ℓ A A' α τ_f τs hr hr'
    have := hcov.1 (π := ⟨i, P⟩) (.base hl hr) (.base hl' hr')
    rwa [hα] at this
  case refine_2 =>
    intro P ℓ A A' β τ_p_0 τ_p τ_c_0 τ_c c c' hr hr'
    exact hgrow.1 (π := ⟨i, P⟩) (.base hl hr) (.base hl' hr')
  case refine_3 =>
    intro P ℓ A A' β₀ β τ_f_0 τ_f τ_p τs hr hr'
    have := hcov.2 (π := ⟨i, P⟩) (.base hl hr) (.base hl' hr')
    rwa [hα] at this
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
    with the agreement of the two halves of every cyclic pair. -/
theorem Env.WellFormed.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (heq : Env.CyclicSetsEq Ω Ω') (hagree : Ω'.CyclicSetsAgree)
    (hbind : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω') ∅ ad) :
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
  have hhid : Ω'.hidden = Ω.hidden := heq.hidden
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := hbind
      mlToMbH := ?mlToMbH
      mbToMlH := ?mbToMlH
      cmlToCmbH := ?cmlToCmbH
      cmbToCmlH := ?cmbToCmlH
      rlToRbH := ?rlToRbH
      rbToRlH := ?rbToRlH
      crlToCrbH := ?crlToCrbH
      crbToCrlH := ?crbToCrlH
      loanUnique := Env.ReadsBack.loansUnique hrb hwf.loanUnique
      borrowUnique := Env.ReadsBack.borrowsUnique hrb hwf.borrowUnique
      sbToSlH := ?sbToSlH
      symbolicAgreement := ?symbolicAgreement
      symbolicConditionalAgreement := ?symbolicConditionalAgreement
      conditionalAgreement := ?conditionalAgreement }
  case mlToMbH =>
    rw [(heq.hctx Γ)]
    intro π_l vis ℓ α_l₀ α_l τ_f τs hr
    obtain ⟨v, hv, he⟩ := back hr
    have hv' := Value.eq_mutLoan_of_eraseCyclicSets he.symm
    subst hv'
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hb, hrel⟩ := hwf.mlToMbH hv
    rcases hb with hb | ⟨τ_c, hb⟩
    · obtain ⟨w, hw, hew⟩ := fwd hb
      simp only [Value.eraseCyclicSets] at hew
      obtain ⟨u, rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hew
      exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, u, .inl hw, hrel⟩
    · obtain ⟨w, hw, hew⟩ := fwd hb
      simp only [Value.eraseCyclicSets] at hew
      obtain ⟨u, rfl, -⟩ := Value.eq_pinnedMutBorrow_of_eraseCyclicSets hew
      exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, u, .inr ⟨τ_c, hw⟩, hrel⟩
  case mbToMlH =>
    rw [(heq.hctx Γ)]
    intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨u, rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl, hrel⟩ := hwf.mbToMlH hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    have hw' := Value.eq_mutLoan_of_eraseCyclicSets hew
    subst hw'
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hw, hrel⟩
  case cmlToCmbH =>
    rw [(heq.hctx Γ)]
    intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he.symm
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hty⟩ := hwf.cmlToCmbH hv
    obtain ⟨w, hw, hew⟩ := fwd hb
    have hew' := hew
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hew
    have hu : u.eraseCyclicSets = v_c.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using hew'
    have hA := hagree.1 hr hw
    subst hA
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, u, hw, hty.of_eraseCyclicSets hu⟩
  case cmbToCmlH =>
    rw [(heq.hctx Γ)]
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨v, hv, he⟩ := back hr
    have he' := he
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he.symm
    have hu : v_c.eraseCyclicSets = u.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using he'
    obtain ⟨π_l, vis, α, τ_f, τs, hl, hty⟩ := hwf.cmbToCmlH hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets hew
    have hA := hagree.1 hw hr
    subst hA
    exact ⟨π_l, vis, α, τ_f, τs, hw, hty.of_eraseCyclicSets hu⟩
  case rlToRbH =>
    rw [(heq.hctx Γ)]
    intro π_l res vis ℓ α₀ β₀ β_l α_l τ_p_l τ_f_l τ_s_l v_c hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨u, rfl, -⟩ := Value.eq_resLoan_of_eraseCyclicSets he.symm
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b₀, τ_f_b, τ_s_b, hb, h₁, h₂⟩ := hwf.rlToRbH hv
    obtain ⟨w, hw, hew⟩ := fwd hb
    have hw' := Value.eq_resBorrow_of_eraseCyclicSets hew
    subst hw'
    exact ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b₀, τ_f_b, τ_s_b, hw, h₁, h₂⟩
  case rbToRlH =>
    rw [(heq.hctx Γ)]
    intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p_b τ_f_b_0 τ_f_b τ_s_b hr
    obtain ⟨v, hv, he⟩ := back hr
    have hv' := Value.eq_resBorrow_of_eraseCyclicSets he.symm
    subst hv'
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hl, h₁, h₂⟩ := hwf.rbToRlH hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨u, rfl, -⟩ := Value.eq_resLoan_of_eraseCyclicSets hew
    exact ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, u, hw, h₁, h₂⟩
  case crlToCrbH =>
    rw [(heq.hctx Γ)]
    intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨v, hv, he⟩ := back hr
    have he' := he
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he.symm
    have hu : v_c.eraseCyclicSets = u.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using he'
    obtain ⟨π_b, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hb, hty, hsub⟩ := hwf.crlToCrbH hv
    obtain ⟨w, hw, hew⟩ := fwd hb
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets hew
    have hA := hagree.2 hr hw
    subst hA
    exact ⟨π_b, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hw, hty.of_eraseCyclicSets hu, hsub⟩
  case crbToCrlH =>
    rw [(heq.hctx Γ)]
    intro π_b ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b hr
    obtain ⟨v, hv, he⟩ := back hr
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he.symm
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hl, hty, hsub⟩ := hwf.crbToCrlH hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    have hew' := hew
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets hew
    have hu : u.eraseCyclicSets = v_c.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using hew'
    have hA := hagree.2 hw hr
    subst hA
    exact ⟨π_l, vis, β_l, τ_f_l, τ_s_l, u, hw, hty.of_eraseCyclicSets hu, hsub⟩
  case sbToSlH =>
    rw [(heq.hctx Γ)]
    intro π_b ℓ α₀ τ₀ α τ hr
    obtain ⟨v, hv, he⟩ := back hr
    have hv' := Value.eq_shrBorrow_of_eraseCyclicSets he.symm
    subst hv'
    obtain ⟨π_l, vis, β, v_l, hl, hle, hss⟩ := hwf.sbToSlH hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    have hew' := hew
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets hew
    exact ⟨π_l, vis, β, u, hw, hle, hss.of_eraseCyclicSets hu⟩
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
theorem Env.WellFormed.of_enlarge_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (heq : Env.CyclicSetsEq Ω Ω') (hagree : Ω'.CyclicSetsAgree)
    (hgrow : Env.CyclicSetsGrow Ω Ω')
    (hcov : Env.EnlargeCovered (Env.hctx Γ Ω) Ω Ω') :
    Env.WellFormed D Δ Γ Ω' ad :=
  hwf.of_cyclicSetsEq heq hagree (by
    rw [(heq.hctx Γ)]
    exact Env.bindingsWf_of_enlarge hwf.bindingsWf heq hgrow hcov)

/-- An enlargement covered in `Γ ∪ {hidden(Ω), ∅}` is covered in `Env.hctx Γ Ω`. -/
theorem Env.EnlargeCovered.toHctx {Γ : LftCtx} {Ω Ω' : Env}
    (hcov : Env.EnlargeCovered (Γ.extend Ω.hidden []) Ω Ω') :
    Env.EnlargeCovered (Env.hctx Γ Ω) Ω Ω' :=
  hcov.mono (Env.extend_le_hctx Γ Ω) fun x =>
    (BC.LftCtx.extend_nil_live Γ Ω.hidden x).trans (Env.hctx_live_mem_iff Γ Ω x).symm

/-- `Env.WellFormed.of_enlarge_hctx` with the coverage in `Γ ∪ {hidden(Ω), ∅}`. -/
theorem Env.WellFormed.of_enlarge {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (heq : Env.CyclicSetsEq Ω Ω') (hagree : Ω'.CyclicSetsAgree)
    (hgrow : Env.CyclicSetsGrow Ω Ω')
    (hcov : Env.EnlargeCovered (Γ.extend Ω.hidden []) Ω Ω') :
    Env.WellFormed D Δ Γ Ω' ad :=
  hwf.of_enlarge_hctx heq hagree hgrow hcov.toHctx

/-! ### Frozen lifetimes, closed cycles and droppability ignore stored sets -/

mutual
/-- Erasing stored cyclic sets commutes with erasing hidden-loan lifetimes. -/
theorem Value.eraseCyclicSets_eraseHidden :
    ∀ v : Value, v.eraseHiddenLoanLifetimes.eraseCyclicSets =
      v.eraseCyclicSets.eraseHiddenLoanLifetimes
  | .lit .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow ..
  | .cyclicResBorrow .. | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none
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
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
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
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .box v => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Value.eraseCyclicSets_eraseHidden v]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Values.eraseCyclicSets_eraseHidden vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.eraseHiddenLoanLifetimes, Value.eraseCyclicSets,
        Values.eraseCyclicSets_eraseHidden vs]
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => by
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

theorem Value.FrozenLifetimesH.of_eraseCyclicSets {Γ : LftCtx} {X : List Lifetime}
    {v v' : Value} (h : Value.FrozenLifetimesH Γ X v)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) : Value.FrozenLifetimesH Γ X v' := by
  unfold Value.FrozenLifetimesH at h ⊢
  rwa [Value.eraseCyclicSets_eraseHidden, he, ← Value.eraseCyclicSets_eraseHidden]

theorem Env.eraseCyclicSets_outFrames (Ω : Env) :
    Ω.eraseCyclicSets.outFrames = Ω.outFrames.eraseCyclicSets := by
  cases Ω with
  | mk es U =>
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
              exact congrArg (fun es' => Env.mk es' ∅) h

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

/-- `Γ ⊢ Ω ≈_cyclic Ω'` keeps the contained fold anchors. -/
theorem Env.AnchorsContained.of_cyclicSetsEq {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.AnchorsContained Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.AnchorsContained Γ Ω' := by
  intro b v' hp
  obtain ⟨v, hv, he⟩ := heq.mem_bindings hp
  rw [heq.hctx Γ, ← Value.anchorsContained_eraseCyclicSets, he,
    Value.anchorsContained_eraseCyclicSets]
  exact h _ _ hv

/-- `hidden_wf` only depends on the environment up to stored cyclic sets. -/
theorem Env.HiddenWf.of_cyclicSetsEq {Γ : LftCtx} {Ω Ω' : Env} (hw : Env.HiddenWf Γ Ω)
    (h : Env.CyclicSetsEq Ω Ω') : Env.HiddenWf Γ Ω' := by
  obtain ⟨hnd, hdisj, hnamed, hanc⟩ := hw
  rw [Env.HiddenWf, h.hidden]
  refine ⟨hnd, hdisj, fun x v' hm => ?_, fun b v' hm => ?_⟩
  · obtain ⟨v, hv, he⟩ := h.mem_bindings hm
    rw [Value.toBC_eq_of_eraseCyclicSets he]
    exact hnamed x v hv
  · obtain ⟨v, hv, he⟩ := h.mem_bindings hm
    rw [← Value.anchorsHidden_eraseCyclicSets, he, Value.anchorsHidden_eraseCyclicSets]
    exact hanc b v hv

mutual
/-- Erasing the stored cyclic sets keeps the initial lifetimes. -/
theorem Value.initLfts_eraseCyclicSets :
    ∀ v : Value, v.eraseCyclicSets.initLfts = v.initLfts
  | .lit .. | .mutLoan .. | .shrBorrow .. | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none
  | .deadMutBorrow _ _ _ _ _ (some _) | .deadShrBorrow _ _ _ (some _)
  | .resBorrow .. | .bot none _ | .fnPtr .. | .cyclicMutLoan .. | .cyclicMutBorrow ..
  | .pinnedMutBorrow .. | .virtualMutLoan .. | .activatedResBorrow .. | .cyclicResBorrow ..
  | .activatedResLoan .. | .cyclicResLoan .. | .var .. | .bot (some _) _ => rfl
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.initLfts, Values.initLfts_eraseCyclicSets vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.initLfts, Value.initLfts_eraseCyclicSets v]
  | .resLoan res _ _ _ _ v _ _ _ _ _ => by
      cases res with
      | false | true =>
        simp only [Value.eraseCyclicSets, Value.initLfts, Value.initLfts_eraseCyclicSets v]
  | .fakeMutLoan _ v | .shrLoan _ _ _ v | .box v | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.initLfts, Value.initLfts_eraseCyclicSets v]
  | .adt _ _ cons _ _ vs _ _ _ => by
      cases cons with
      | false | true =>
        simp only [Value.eraseCyclicSets, Value.initLfts, Values.initLfts_eraseCyclicSets vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.eraseCyclicSets, Value.initLfts, Values.initLfts_eraseCyclicSets vs]

theorem Values.initLfts_eraseCyclicSets :
    ∀ vs : List Value, Values.initLfts (Values.eraseCyclicSets vs) = Values.initLfts vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseCyclicSets, Values.initLfts, Value.initLfts_eraseCyclicSets v,
        Values.initLfts_eraseCyclicSets vs]
end

theorem Env.OuterFramesFrozen.of_cyclicSetsEq {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterFramesFrozen Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.OuterFramesFrozen Γ Ω' := by
  have hout : Env.CyclicSetsEq Ω.outFrames Ω'.outFrames := by
    unfold Env.CyclicSetsEq
    rw [← Env.eraseCyclicSets_outFrames, ← Env.eraseCyclicSets_outFrames, heq]
  intro b v' hp
  obtain ⟨v, hv, he⟩ := hout.mem_bindings hp
  rw [Value.toBC_eq_of_eraseCyclicSets he, ← Value.initLfts_eraseCyclicSets v',
    he, Value.initLfts_eraseCyclicSets]
  exact h _ _ hv

/-- `outer_anchor` (stored form) across `Env.CyclicSetsEq` (round m151D; twin of
    `Env.OuterFramesFrozen.of_cyclicSetsEq`). -/
theorem Env.OuterAnchStoredP_m155I.of_cyclicSetsEq {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterAnchStoredP_m155I Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.OuterAnchStoredP_m155I Γ Ω' := by
  have hout : Env.CyclicSetsEq Ω.outFrames Ω'.outFrames := by
    unfold Env.CyclicSetsEq
    rw [← Env.eraseCyclicSets_outFrames, ← Env.eraseCyclicSets_outFrames, heq]
  intro x v' hp
  obtain ⟨v, hv, he⟩ := hout.mem_bindings hp
  rw [heq.hctx Γ]
  exact (h _ _ hv).of_eraseCyclicSets he

theorem Env.AnonDroppable.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.AnonDroppable D Δ Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.AnonDroppable D Δ Γ Ω' := by
  intro b v' hp hb
  obtain ⟨v, hv, he⟩ := heq.mem_bindings hp
  exact (h hv hb).of_eraseCyclicSets he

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
    (hal : ∀ p ∈ Ω.bindings, p.2.AllValidLifetimes Γ) (hw : EnvWrite Ω π n Ω')
    (hn : n.AllValidLifetimes Γ) : ∀ p ∈ Ω'.bindings, p.2.AllValidLifetimes Γ := by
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
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τ_s : List BC.Ty} {v_c : Value}
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hsub : Α_c ⊆ Α'_c)
    (hwb : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁)
    (hwl : EnvWrite Ω₁ π_l (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) Ω') :
    Env.CyclicSetsGrow Ω Ω' ∧
      ((∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
          ∃ x ∈ Ω.alphaAt Γ π_l, LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) →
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
    {τ_f τ_b_0 τ_b τ_p : BC.Ty} {τ_s τ'_s : List BC.Ty} {v_c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hsub : Α_c ⊆ Α'_c)
    (hwl : EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) Ω') :
    Env.CyclicSetsGrow Ω Ω' ∧
      ((∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
          ∃ x ∈ BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π_b),
            LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) →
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
  have hhid : Ω'.hidden = Ω.hidden := h.cyclicSetsEq.hidden
  unfold Env.AllValidLifetimes at hal ⊢
  simp only [Value.AllValidLifetimes.hctx_iff] at hal ⊢
  rw [hhid]
  have hread : ∀ {Ω₂ : Env} {π : Path} {v : Value},
      (∀ p ∈ Ω₂.bindings, p.2.AllValidLifetimes (Γ.extend Ω.hidden [])) →
      EnvRead Ω₂ π v → v.AllValidLifetimes (Γ.extend Ω.hidden []) := by
    intro Ω₂ π v hal₂ hr
    cases hr with
    | base hlook hinner =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
        exact Value.AllValidLifetimes.read (hal₂ (b, _) hmem) hinner
  cases h with
  | mutable hb hl _ hvalid hwb hwl =>
      replace hvalid := fun γ hγ => BC.LftValid.hctx_iff.mp (hvalid γ hγ)
      obtain ⟨hβ, -, hτp, hτc, hvc⟩ := hread hal hb
      have hal₁ := Env.AllValidLifetimes.envWrite hal hwb
        ⟨hβ, hvalid, hτp, hτc, hvc⟩
      obtain ⟨hα, -, hτf, hτs⟩ := hread hal₁ (hwb.enlargeMut_loan_read hb hl)
      exact Env.AllValidLifetimes.envWrite hal₁ hwl
        ⟨hα, hvalid, hτf, hτs⟩
  | reserved hl hb _ hvalid hwl hwb =>
      replace hvalid := fun γ hγ => BC.LftValid.hctx_iff.mp (hvalid γ hγ)
      obtain ⟨hβ₀, hβ, -, hvc, hτf, hτs⟩ := hread hal hl
      have hal₁ := Env.AllValidLifetimes.envWrite hal hwl
        ⟨hβ₀, hβ, hvalid, hvc, hτf, hτs⟩
      obtain ⟨hβ₀', hβ_b, -, hτb, hτp, hτs'⟩ := hread hal₁ (hwl.enlargeRes_borrow_read hl hb)
      exact Env.AllValidLifetimes.envWrite hal₁ hwb
        ⟨hβ₀', hβ_b, hvalid, hτb, hτp, hτs'⟩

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

/-- `hidden_pinned` only depends on the environment up to the stored cyclic sets. -/
theorem Env.HiddenPinned.of_cyclicSetsEq {Ω Ω' : Env} (h : Ω.HiddenPinned Γ)
    (heq : Env.CyclicSetsEq Ω Ω') : Ω'.HiddenPinned Γ := by
  intro x v' hp
  obtain ⟨v, hv, he⟩ := heq.mem_bindings hp
  rw [heq.hidden, ← Value.initLfts_eraseCyclicSets v', he, Value.initLfts_eraseCyclicSets,
    Env.prot_congr rfl heq.hidden (by simp only [Env.anchors, heq.folds])]
  exact h x v hv

/-- `pinned_links` only depends on the environment up to the stored cyclic sets. -/
theorem Env.PinnedLinks.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.PinnedLinks D Δ Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.PinnedLinks D Δ Γ Ω' := by
  intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
  obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_pinnedMutBorrow_of_eraseCyclicSets he.symm
  obtain ⟨π_l, vis, α_l, τ_f, τs, hl, hsub, hty⟩ := h π_b ℓ α₀ _ τ_p_0 τ_p τ_c u hv
  obtain ⟨w, hw, hew⟩ := EnvRead.cyclicSetsEq hl heq
  simp only [Value.eraseCyclicSets] at hew
  rw [Value.eq_mutLoan_of_eraseCyclicSets hew.symm] at hw
  rw [(heq.hctx Γ)]
  exact ⟨π_l, vis, α_l, τ_f, τs, hw, hsub, hty.of_eraseCyclicSets hu.symm⟩

/-- **A BC header transports along `Env.CyclicSetsEq`** when erasing the cyclic sets keeps BC
    views (`hbc`): visibility, the folded ancestor's metadata and its field's visibility only read
    the erased values. -/
theorem Env.CyclicSetsEq.bcHeaderAt {D : BC.DeclCtx} {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω')
    (hbc : ∀ {u w : Value}, u.eraseCyclicSets = w.eraseCyclicSets → w.toBC = u.toBC)
    {π : Path} {β : Option Lifetime} {P C : BC.Ty} (h : Ω.BCHeaderAt D π β P C) :
    Ω'.BCHeaderAt D π β P C := by
  have hbind : ∀ (i : Nat) (b : BC.Binder) (v : Value), Ω.bindings[i]? = some (b, v) →
      ∃ v', Ω'.bindings[i]? = some (b, v') ∧ v.eraseCyclicSets = v'.eraseCyclicSets := by
    intro i b v hi
    have hb := congrArg (fun E : Env => E.bindings[i]?) heq
    simp only [Env.eraseCyclicSets_bindings, List.getElem?_map, hi, Option.map_some] at hb
    obtain ⟨⟨b', v'⟩, hv', he⟩ := Option.map_eq_some_iff.mp hb.symm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    exact ⟨v', hv', he.symm⟩
  cases h with
  | visible hv hr he =>
      obtain ⟨b, v, hbv, hva⟩ := hv
      obtain ⟨v', hbv', hev⟩ := hbind _ _ _ hbv
      obtain ⟨u', hr', heu⟩ := EnvRead.cyclicSetsEq hr heq
      refine .visible ⟨b, v', hbv', ?_⟩ hr' (by rw [hbc heu]; exact he)
      rw [← Value.visibleAlong_eraseCyclicSets, ← hev, Value.visibleAlong_eraseCyclicSets]
      exact hva
  | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs hvf hr hk hvis hd hτf hst =>
      obtain ⟨b, root, hbr, hra⟩ := hvf
      obtain ⟨root', hbr', her⟩ := hbind _ _ _ hbr
      obtain ⟨u', hr', heu⟩ := EnvRead.cyclicSetsEq hr heq
      cases u' with
      | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
          simp only [Value.eraseCyclicSets, Value.adt.injEq] at heu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, hυs, rfl, rfl, rfl⟩ := heu
          rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at hυs
          have hk' := congrArg (fun l => l[k]?) hυs
          simp only [List.getElem?_map, hk, Option.map_some] at hk'
          obtain ⟨υ', hυ', he'⟩ := Option.map_eq_some_iff.mp hk'.symm
          refine .folded hpos hprojs ⟨b, root', hbr', ?_⟩ hr' hυ' ?_ hd hτf hst
          · rw [← Value.visibleAlongUpToFolded_eraseCyclicSets, ← her,
              Value.visibleAlongUpToFolded_eraseCyclicSets]
            exact hra
          · rw [← Value.visibleAlong_eraseCyclicSets, he', Value.visibleAlong_eraseCyclicSets]
            exact hvis
      | bot o τ =>
          cases o with
          | none => simp [Value.eraseCyclicSets] at heu
          | some u₀ => simp [Value.eraseCyclicSets] at heu
      | _ => simp [Value.eraseCyclicSets] at heu

/-- `frozen_kill_steps` only depends on the environment up to the stored cyclic sets. -/
theorem Env.FrozenKillStepsV1.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.FrozenKillStepsV1 D Δ Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.FrozenKillStepsV1 D Δ Γ Ω' := by
  have ha : Ω.anchors = Ω'.anchors := by simp only [Env.anchors, heq.folds]
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
  obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  rw [← Env.prot_congr rfl heq.hidden.symm ha, heq.hidden, ← heq.outsideCurFrame_iff] at hcond
  have hfold₀ : ¬ Ω.InsideFoldedHidingChain π_b α₀ := by
    refine fun hi => hfold ?_
    obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩ := hi
    obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq
    cases x with
    | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
        obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hex
        refine ⟨π_f, e, S, _, _, _, _, _, _, _, _, hpos, hprojs, hx, ?_⟩
        rwa [← Env.chain_congr heq.hidden.symm ha α₀]
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | _ => simp [Value.eraseCyclicSets] at hex
  obtain ⟨hn, hs⟩ := h π_b ℓ α₀ α τ_p_0 τ_p u
    ⟨hv, fun hvis => hnv ((heq.visiblePath_iff π_b).mp hvis), hcond, hfold₀⟩
  have hnh : Ω'.InsideFoldedNotHiding π_b α₀ → Ω.InsideFoldedNotHiding π_b α₀ := by
    rintro ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩
    obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq.symm
    cases x with
    | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
        simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
        obtain ⟨rfl, rfl, rfl, rfl, rfl, hυs, rfl, rfl, rfl⟩ := hex
        rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at hυs
        have hk := congrArg (fun l => l[k]?) hυs
        simp only [List.getElem?_map, hυ, Option.map_some] at hk
        obtain ⟨υ', hυ', he'⟩ := Option.map_eq_some_iff.mp hk.symm
        refine ⟨ρ, k, S, T, n, αs, τs, υs', ηs, ζ, φ, υ', hpos, hQ,
          (heq.visiblePathUpToFolded_iff ρ).mpr hvf, hx, hη, hυ', ?_⟩
        rw [← Value.visibleAlong_eraseCyclicSets, he', Value.visibleAlong_eraseCyclicSets]
        exact hvυ
    | bot o τ =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
        cases o with
        | none => simp [Value.eraseCyclicSets] at hex
        | some u₀ => simp [Value.eraseCyclicSets] at hex
    | _ => simp [Value.eraseCyclicSets] at hex
  rw [(heq.hctx Γ)]
  exact ⟨fun hα => (hn (hα.imp_right hnh)).of_eraseCyclicSets hu.symm,
    fun hα => (hs hα).of_eraseCyclicSets hu.symm⟩

/-- `Env.FrozenKillStepsV1.of_cyclicSetsEq` without held values. -/
theorem Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : Env.FrozenKillStepsHeld D Δ Γ 0 Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.FrozenKillStepsHeld D Δ Γ 0 Ω' :=
  Env.frozenKillStepsHeld_zero.mpr ((Env.frozenKillStepsHeld_zero.mp h).of_cyclicSetsEq heq)

theorem Value.revealableChildAt_eraseCyclicSets (v : Value) (e : PathElem) :
    v.eraseCyclicSets.revealableChildAt e = (v.revealableChildAt e).map Value.eraseCyclicSets := by
  cases v with
  | activatedResBorrow =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp [Value.eraseCyclicSets, Value.revealableChildAt, Value.upToFoldedChildAt]
  | bot o =>
      cases o with
      | none => simp [Value.eraseCyclicSets, Value.revealableChildAt, Value.upToFoldedChildAt]
      | some => simp [Value.eraseCyclicSets, Value.revealableChildAt, Value.upToFoldedChildAt]
  | deadMutBorrow _ _ _ _ _ v? | deadShrBorrow _ _ _ v? =>
      cases v? with
      | none =>
          simp only [Value.revealableChildAt]
          exact Value.upToFoldedChildAt_eraseCyclicSets _ e
      | some =>
          simp only [Value.revealableChildAt]
          exact Value.upToFoldedChildAt_eraseCyclicSets _ e
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | resBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
    | fnPtr | ifThenElse | variants =>
      simp only [Value.revealableChildAt]
      exact Value.upToFoldedChildAt_eraseCyclicSets _ e

theorem Value.revealableAlong_eraseCyclicSets (v : Value) (P : PathElems) :
    v.eraseCyclicSets.RevealableAlong P ↔ v.RevealableAlong P := by
  induction P generalizing v with
  | nil => simp [Value.revealableAlong_nil]
  | cons e P ih =>
      simp only [Value.revealableAlong_cons, Value.revealableChildAt_eraseCyclicSets,
        Option.map_eq_some_iff]
      constructor
      · rintro ⟨c, ⟨u, hu, rfl⟩, hv⟩
        exact ⟨u, hu, (ih u).mp hv⟩
      · rintro ⟨u, hu, hv⟩
        exact ⟨u.eraseCyclicSets, ⟨u, hu, rfl⟩, (ih u).mpr hv⟩

theorem Env.CyclicSetsEq.revealablePath_iff {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω')
    (π : Path) : Ω.RevealablePath π ↔ Ω'.RevealablePath π := by
  have hb := congrArg (fun Ω₀ : Env => Ω₀.bindings[π.pos]?) heq
  simp only [Env.eraseCyclicSets_bindings, List.getElem?_map] at hb
  have dir : ∀ {Ω₁ Ω₂ : Env},
      Ω₁.bindings[π.pos]?.map (fun p => (p.1, p.2.eraseCyclicSets)) =
        Ω₂.bindings[π.pos]?.map (fun p => (p.1, p.2.eraseCyclicSets)) →
      Ω₁.RevealablePath π → Ω₂.RevealablePath π := by
    intro Ω₁ Ω₂ he ⟨x, v, hv, hvis⟩
    rw [hv] at he
    obtain ⟨⟨b, u⟩, hu, hbu⟩ := Option.map_eq_some_iff.mp he.symm
    simp only [Prod.mk.injEq] at hbu
    obtain ⟨rfl, hvu⟩ := hbu
    refine ⟨x, u, hu, ?_⟩
    rw [← Value.revealableAlong_eraseCyclicSets, hvu, Value.revealableAlong_eraseCyclicSets]
    exact hvis
  exact ⟨dir hb, dir hb.symm⟩

/-- The held v2 body without held values only depends on the environment up to the stored
    cyclic sets (twin of `Env.FrozenKillStepsHeld.of_cyclicSetsEq_nil`). -/
theorem Env.FrozenKillStepsHeld2.of_cyclicSetsEq_nil {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω' := by
  have ha : Ω.anchors = Ω'.anchors := by simp only [Env.anchors, heq.folds]
  have hbc : ∀ {u w : Value}, u.eraseCyclicSets = w.eraseCyclicSets → w.toBC = u.toBC :=
    fun hu => by rw [← Value.toBC_eraseCyclicSets, ← hu, Value.toBC_eraseCyclicSets]
  refine h.transport' (heq.hctx Γ) ?_ ?_
  · intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hcond
    obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
    refine ⟨π_b, u, hv, hbc hu, fun hvis => hnv ((heq.visiblePath_iff π_b).mp hvis), ?_, ?_, ?_⟩
    · unfold Env.FksSubject at hcond ⊢
      rwa [← Env.prot_congr rfl heq.hidden.symm ha, heq.hidden, ← heq.outsideCurFrame_iff]
        at hcond
    · intro hi
      obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩ := hi
      obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq
      cases x with
      | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
          simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
          obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hex
          refine ⟨π_f, e, S, _, _, _, _, _, _, _, _, hpos, hprojs, hx, ?_⟩
          rwa [← Env.chain_congr heq.hidden.symm ha α₀]
      | bot o τ =>
          cases o with
          | none => simp [Value.eraseCyclicSets] at hex
          | some u₀ => simp [Value.eraseCyclicSets] at hex
      | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
          cases o with
          | none => simp [Value.eraseCyclicSets] at hex
          | some u₀ => simp [Value.eraseCyclicSets] at hex
      | _ => simp [Value.eraseCyclicSets] at hex
    · rintro (hl | hl | ⟨hh, hl | hl⟩)
      · left
        obtain ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩ := hl
        obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq.symm
        cases x with
        | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
            simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
            obtain ⟨rfl, rfl, rfl, rfl, rfl, hυs, rfl, rfl, rfl⟩ := hex
            rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at hυs
            have hk := congrArg (fun l => l[k]?) hυs
            simp only [List.getElem?_map, hυ, Option.map_some] at hk
            obtain ⟨υ', hυ', he'⟩ := Option.map_eq_some_iff.mp hk.symm
            refine ⟨ρ, k, S, T, n, αs, τs, υs', ηs, ζ, φ, υ', hpos, hQ,
              (heq.visiblePathUpToFolded_iff ρ).mpr hvf, hx, hη, hυ', ?_⟩
            rw [← Value.visibleAlong_eraseCyclicSets, he', Value.visibleAlong_eraseCyclicSets]
            exact hvυ
        | bot o τ =>
            cases o with
            | none => simp [Value.eraseCyclicSets] at hex
            | some u₀ => simp [Value.eraseCyclicSets] at hex
        | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
            cases o with
            | none => simp [Value.eraseCyclicSets] at hex
            | some u₀ => simp [Value.eraseCyclicSets] at hex
        | _ => simp [Value.eraseCyclicSets] at hex
      · exact absurd hl Env.not_insideFoldedNotHidingHeld_zero
      · exact .inr (.inr ⟨by rwa [heq.hidden] at hh, .inl ((heq.revealablePath_iff π_b).mpr hl)⟩)
      · exact absurd hl Env.not_revealablePathHeld_zero
  · intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv ho hh hαh
    obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
    exact ⟨π_b, u, hv, hbc hu, fun hvis => hnv ((heq.visiblePath_iff π_b).mp hvis),
      (heq.outsideCurFrame_iff π_b).mpr ho, by rwa [heq.hidden] at hh, by rwa [heq.hidden] at hαh⟩

theorem Value.hardInitLfts_eraseCyclicSets (v : Value) :
    v.eraseCyclicSets.hardInitLfts = v.hardInitLfts := by
  cases v with
  | bot o τ => cases o with | none | some => simp [Value.eraseCyclicSets, Value.hardInitLfts]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
      simp [Value.eraseCyclicSets, Value.hardInitLfts]

theorem Value.isContentContainer_eraseCyclicSets (v : Value) :
    v.eraseCyclicSets.IsContentContainer ↔ v.IsContentContainer := by
  cases v with
  | adt T n cons αs τs υs ηs ζ φ =>
      cases cons with | false | true => simp [Value.eraseCyclicSets, Value.IsContentContainer]
  | bot o τ => cases o with | none | some => simp [Value.eraseCyclicSets, Value.IsContentContainer]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseCyclicSets, Value.IsContentContainer]

theorem Value.forgetSourceAt_eraseCyclicSets_none (v : Value) (e : PathElem) :
    v.eraseCyclicSets.forgetSourceAt e = none ↔ v.forgetSourceAt e = none := by
  cases v with
  | bot o τ =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.eraseCyclicSets, Value.forgetSourceAt]
  | resLoan res =>
      cases res with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.eraseCyclicSets, Value.forgetSourceAt]
  | deadMutBorrow _ _ _ _ _ v? | deadShrBorrow _ _ _ v? =>
      cases v? with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.forgetSourceAt]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
    | adt | fnPtr | ifThenElse | variants =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.eraseCyclicSets, Value.forgetSourceAt]

theorem Value.forgetFreeAlong_eraseCyclicSets :
    ∀ (v : Value) (P : PathElems), v.eraseCyclicSets.ForgetFreeAlong P ↔ v.ForgetFreeAlong P
  | _, [] => by simp [Value.ForgetFreeAlong]
  | v, e :: P => by
      simp only [Value.ForgetFreeAlong, Value.forgetSourceAt_eraseCyclicSets_none,
        Value.childAt_eraseCyclicSets]
      refine and_congr_right fun _ => ⟨fun h c hc => ?_, fun h c hc => ?_⟩
      · exact (Value.forgetFreeAlong_eraseCyclicSets c P).mp (h _ (by rw [hc]; rfl))
      · obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
        exact (Value.forgetFreeAlong_eraseCyclicSets c' P).mpr (h c' hc')

/-- `outer_revealed_covered` only depends on the environment up to the stored cyclic sets. -/
theorem Env.OuterRevealedCovered.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.OuterRevealedCovered D Δ Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.OuterRevealedCovered D Δ Γ Ω' := by
  intro x root' Q₀ e R y' c' u' hmem hvis hy' hct' hyc' hu' hfree hmb ha
  have hout : Env.CyclicSetsEq Ω.outFrames Ω'.outFrames := by
    unfold Env.CyclicSetsEq at heq ⊢
    rw [← Env.eraseCyclicSets_outFrames, ← Env.eraseCyclicSets_outFrames, heq]
  obtain ⟨root, hmem₀, hroot⟩ := hout.mem_bindings hmem
  obtain ⟨y, hy, hye⟩ := Read.cyclicSetsEq hy' hroot
  have hc₀ : y.eraseCyclicSets.childAt e = some c'.eraseCyclicSets := by
    rw [← hye, Value.childAt_eraseCyclicSets, hyc']; rfl
  rw [Value.childAt_eraseCyclicSets] at hc₀
  obtain ⟨c, hyc, hce⟩ := Option.map_eq_some_iff.mp hc₀
  obtain ⟨u, hu, hue⟩ := Read.cyclicSetsEq hu' hce.symm
  have hu_eq : u'.eraseCyclicSets = u.eraseCyclicSets := hue
  obtain ⟨R₁, R₂, w, hR, hw, Α, inside, hf⟩ := h x root Q₀ e R y c u hmem₀
    ((Value.visibleAlong_eraseCyclicSets root Q₀).mp
      (hroot ▸ (Value.visibleAlong_eraseCyclicSets root' Q₀).mpr hvis))
    hy ((Value.isContentContainer_eraseCyclicSets y).mp
      (hye ▸ (Value.isContentContainer_eraseCyclicSets y').mpr hct')) hyc hu
    ((Value.forgetFreeAlong_eraseCyclicSets root _).mp
      (hroot ▸ (Value.forgetFreeAlong_eraseCyclicSets root' _).mpr hfree))
    (fun ℓ α₀ α τ_p_0 τ_p w hw => by
      subst hw
      simp only [Value.eraseCyclicSets] at hu_eq
      obtain ⟨w', rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets hu_eq
      exact hmb ℓ α₀ α τ_p_0 τ_p w' rfl)
    (by
      obtain ⟨a, ha, hfz⟩ := ha
      refine ⟨a, ?_, ?_⟩
      · rw [← Value.hardInitLfts_eraseCyclicSets, ← hu_eq, Value.hardInitLfts_eraseCyclicSets]
        exact ha
      · rw [heq.hidden] at hfz
        exact hfz)
  obtain ⟨w', hw', hwe⟩ := Read.cyclicSetsEq hw hce
  refine ⟨R₁, R₂, w', hR, hw', Α, inside, ?_⟩
  rw [(heq.hctx Γ), ← Value.toBC_eraseCyclicSets w', ← hwe,
    Value.toBC_eraseCyclicSets]
  exact hf

/-! ### Preservation of the invariants -/

/-- **`Γ ⊢ Ω ≈_cyclic Ω'` preserves `Env.WellFormedAndLive`**, provided the new
    members of every anchor's set are covered at that anchor in `Ω`
    (`Env.EnlargeCovered`). -/
theorem EnlargeCyclicSets.preserves_wellFormedAndLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {ad : Bool} (h : EnlargeCyclicSets Γ Ω Ω')
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad)
    (hcov : Env.EnlargeCovered (Env.hctx Γ Ω) Ω Ω') :
    Env.WellFormedAndLive D Δ Γ Ω' ad := by
  have heq := h.cyclicSetsEq
  have hagree := (h.readsBack_agree hwf.cyclicSetsAgree
    (fun h₁ h₂ h₃ h₄ => hwf.loanUnique h₁ h₂ h₃ h₄)
    (fun h₁ h₂ h₃ h₄ => hwf.borrowUnique h₁ h₂ h₃ h₄)).2
  exact
    { toWellFormed :=
        hwf.toWellFormed.of_enlarge_hctx heq hagree h.cyclicSetsGrow hcov
      allLive := h.allValidLifetimes hwf.allLive }

/-- Erasing-equal cyclic sets keep `var_frozen`: a type-variable payload of `Ω'` agrees with
    one of `Ω` up to the cyclic sets, which `Value.Frozen` does not read. -/
theorem Env.VarPayloadsFrozen.of_cyclicSetsEq {Γ : LftCtx} {Ω Ω' : Env}
    (h : Env.VarPayloadsFrozen Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') : Env.VarPayloadsFrozen Γ Ω' := by
  intro p' hp' P name w hr
  obtain ⟨v, hv, he⟩ := heq.mem_bindings hp'
  obtain ⟨r₁, hr₁, hre⟩ := Read.cyclicSetsEq hr he
  cases r₁ with
  | var name' w₁ =>
      simp only [Value.eraseCyclicSets, Value.var.injEq] at hre
      obtain ⟨rfl, hwe⟩ := hre
      exact (h _ hv hr₁).of_eraseCyclicSets hwe
  | bot v τ =>
      cases v with | none | some => simp [Value.eraseCyclicSets] at hre
  | _ => simp [Value.eraseCyclicSets] at hre

/-- Pinning blockers do not read the stored cyclic sets. -/
theorem Value.pinBlocks_eraseCyclicSets {H : Lifetime → Prop} (v : Value) :
    v.eraseCyclicSets.PinBlocks H ↔ v.PinBlocks H := by
  cases v with
  | bot v τ =>
      cases v with | none | some => simp [Value.eraseCyclicSets, Value.PinBlocks]
  | resLoan res =>
      cases res with
      | false | true =>
        simp [Value.eraseCyclicSets, Value.PinBlocks, Value.ownHidden,
      Value.foldInfo]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan
    | box | adt | fnPtr | ifThenElse | variants =>
      simp [Value.eraseCyclicSets, Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- Pinnable paths transport back along `Env.CyclicSetsEq`. -/
theorem Env.CyclicSetsEq.pinnablePath {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω')
    {α₀ : Lifetime} {π : Path} (h : Ω'.PinnablePath α₀ π) : Ω.PinnablePath α₀ π := by
  obtain ⟨x, root', hb', hp⟩ := h
  have hb := congrArg (fun E => E.bindings[π.pos]?) heq
  simp only [Env.eraseCyclicSets_bindings, List.getElem?_map, hb', Option.map_some] at hb
  obtain ⟨⟨b, root⟩, hroot, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  have hc : Ω.chain α₀ = Ω'.chain α₀ :=
    Env.chain_congr heq.hidden.symm (by simp only [Env.anchors, heq.folds]) α₀
  refine ⟨x, root, hroot, fun P₁ e P₂ w hP hr hblk => ?_⟩
  obtain ⟨w', hr', hwe⟩ := hr.cyclicSetsEq he
  apply hp P₁ e P₂ w' hP hr'
  rw [← Value.pinBlocks_eraseCyclicSets, ← hwe, Value.pinBlocks_eraseCyclicSets, ← hc]
  exact hblk

/-- **L7.2 along `Env.CyclicSetsEq`**: the borrows, pinnable paths, hidden lifetimes and anchor
    pairs agree. -/
theorem Env.HiddenPinned2.of_cyclicSetsEq {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.HiddenPinned2 Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') : Env.HiddenPinned2 Γ Ω' := by
  refine h.transport (fun π ℓ α₀ α τ_p_0 τ_p w hr hpin _ => ?_)
    (fun a ha => by rwa [heq.hidden] at ha)
    (le_of_eq (Env.prot_congr rfl heq.hidden.symm (by simp only [Env.anchors, heq.folds])))
  obtain ⟨v, hr₀, he⟩ := hr.cyclicSetsEq heq.symm
  cases v with
  | lit | var | tuple | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
        simp only [Value.eraseCyclicSets, Value.eraseCyclicSets_deadMutBorrow,
          Value.eraseCyclicSets_deadShrBorrow, reduceCtorEq] at he
  | mutBorrow =>
      simp only [Value.eraseCyclicSets] at he
      rename_i ℓ' α₀' α' τ₀' τ' w'
      simp only [Value.mutBorrow.injEq] at he
      obtain ⟨rfl, rfl, -, rfl, -, -⟩ := he
      exact ⟨π, α', τ', w', hr₀, heq.pinnablePath hpin⟩
  | bot =>
      simp only [Value.eraseCyclicSets] at he
      rename_i v τ
      cases v with | none | some => simp [Value.eraseCyclicSets] at he

/-- `CurHiddenPinned2V` along `Env.CyclicSetsEq`. -/
theorem Env.CurHiddenPinned2V.of_cyclicSetsEq {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.CurHiddenPinned2V Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.CurHiddenPinned2V Γ Ω' := by
  have hcurLen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    have hlen := congrArg (fun E => E.curFrame.bindings.length) heq
    simp only [Env.eraseCyclicSets_curFrame, Env.eraseCyclicSets_bindings, List.length_map] at hlen
    exact hlen.symm
  refine h.transport (fun π ℓ α₀ a τ_p_0 τ_p w hr hcur hpin _ => ?_)
    (fun a ha => by rwa [heq.hidden] at ha)
    (le_of_eq (Env.prot_congr rfl heq.hidden.symm (by simp only [Env.anchors, heq.folds])))
  obtain ⟨v, hr₀, he⟩ := hr.cyclicSetsEq heq.symm
  cases v with
  | lit | var | tuple | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
        simp only [Value.eraseCyclicSets, Value.eraseCyclicSets_deadMutBorrow,
          Value.eraseCyclicSets_deadShrBorrow, reduceCtorEq] at he
  | mutBorrow =>
      simp only [Value.eraseCyclicSets] at he
      rename_i ℓ' α₀' α' τ₀' τ' w'
      simp only [Value.mutBorrow.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := he
      refine ⟨π, ℓ, α₀, τ_p_0, τ', w', hr₀, ?_, heq.pinnablePath hpin⟩
      intro hout
      apply hcur
      unfold Env.OutsideCurFrame at hout ⊢
      omega
  | bot =>
      simp only [Value.eraseCyclicSets] at he
      rename_i v τ
      cases v with | none | some => simp [Value.eraseCyclicSets] at he

/-- A fold read along `Env.CyclicSetsEq` reads a fold with the same metadata. -/
private theorem Env.CyclicSetsEq.read_adt {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω') {π : Path}
    {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hr : EnvRead Ω π (.adt T n cons hdr τs vs ηs ζ φ)) :
    ∃ vs', EnvRead Ω' π (.adt T n cons hdr τs vs' ηs ζ φ) := by
  obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hr heq
  cases x with
  | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
      simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hex
      exact ⟨_, hx⟩
  | bot o τ =>
      cases o with
      | none => simp [Value.eraseCyclicSets] at hex
      | some u₀ => simp [Value.eraseCyclicSets] at hex
  | _ => simp [Value.eraseCyclicSets] at hex

/-- `Env.InsideFoldedHidingChain` along `Env.CyclicSetsEq`. -/
private theorem Env.InsideFoldedHidingChain.of_cyclicSetsEq {Ω Ω' : Env}
    (heq : Env.CyclicSetsEq Ω Ω') {π : Path} {α₀ : Lifetime}
    (hi : Ω.InsideFoldedHidingChain π α₀) : Ω'.InsideFoldedHidingChain π α₀ := by
  have ha : Ω.anchors = Ω'.anchors := by simp only [Env.anchors, heq.folds]
  obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩ := hi
  obtain ⟨vs', hx⟩ := heq.read_adt hrQ
  refine ⟨π_f, e, S, _, _, _, _, _, _, _, _, hpos, hprojs, hx, ?_⟩
  rwa [← Env.chain_congr heq.hidden.symm ha α₀]

/-- `Env.frz` along `Env.CyclicSetsEq`: the anchor pairs agree. -/
private theorem Env.CyclicSetsEq.frz_eq {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω') (Γ : LftCtx) :
    Env.frz Γ Ω' = Env.frz Γ Ω := by
  have ha : Ω.anchors = Ω'.anchors := by simp only [Env.anchors, heq.folds]
  unfold Env.frz
  exact Finset.Subset.antisymm
    (Env.reach_mono_of_anchors subset_rfl fun p hp => ha ▸ hp)
    (Env.reach_mono_of_anchors subset_rfl fun p hp => ha.symm ▸ hp)

/-- A dead plain mutable borrow read along `Env.CyclicSetsEq` (from `Ω'` back to `Ω`): the same
    borrow, with a current value equal up to cyclic sets. -/
private theorem Env.CyclicSetsEq.read_deadMB {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω')
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω' π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    ∃ w₀, EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₀) ∧
      w.eraseCyclicSets = w₀.eraseCyclicSets := by
  obtain ⟨v, hr₀, he⟩ := hr.cyclicSetsEq heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  exact ⟨u, hr₀, hu.symm⟩

/-- A mutable borrow of any view read along `Env.CyclicSetsEq` (from `Ω'` back to `Ω`): the same
    borrow, with a current value equal up to cyclic sets. -/
private theorem Env.CyclicSetsEq.read_MB {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω')
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ w₀, EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧
      w.eraseCyclicSets = w₀.eraseCyclicSets := by
  obtain ⟨v, hr₀, he⟩ := hr.cyclicSetsEq heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  exact ⟨u, hr₀, hu.symm⟩

/-- **The live half of `outer_prot_forms` along `Env.CyclicSetsEq`**: the subjects agree up to
    cyclic sets, which neither the kill-step forms nor the classes read. -/
theorem Env.OuterProtKillForms.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.OuterProtKillForms D Δ Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.OuterProtKillForms D Δ Γ Ω' := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hfold ho hvis hh hp hnf
  obtain ⟨w₀, hr₀, hw⟩ := heq.read_MB hr
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω :=
    Env.prot_congr rfl heq.hidden (by simp only [Env.anchors, heq.folds])
  rw [hP] at hp
  rw [heq.frz_eq Γ] at hnf
  rw [heq.hidden] at hh
  rw [(heq.hctx Γ)]
  exact (h π_b ℓ α₀ a τ_p_0 τ_p w₀ hr₀ (fun hi => hfold (hi.of_cyclicSetsEq heq))
    ((heq.outsideCurFrame_iff π_b).mpr ho) (fun hv => hvis ((heq.visiblePath_iff π_b).mp hv))
    hh hp hnf).of_eraseCyclicSets hw

/-- **P2-K-H along `Env.CyclicSetsEq`** (round m287A; twin of
    `Env.OuterProtKillForms.of_cyclicSetsEq`). -/
theorem Env.OuterProtKillFormsH_m281I.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : Env.OuterProtKillFormsH_m281I D Δ Γ Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.OuterProtKillFormsH_m281I D Δ Γ Ω' := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr ho hvis ha hp hnf hne
  obtain ⟨w₀, hr₀, hw⟩ := heq.read_MB hr
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω :=
    Env.prot_congr rfl heq.hidden (by simp only [Env.anchors, heq.folds])
  rw [hP] at hp
  rw [heq.frz_eq Γ] at hnf
  rw [heq.hidden] at ha
  rw [(heq.hctx Γ)]
  exact (h π_b ℓ α₀ a τ_p_0 τ_p w₀ hr₀
    ((heq.outsideCurFrame_iff π_b).mpr ho) (fun hv => hvis ((heq.visiblePath_iff π_b).mp hv))
    ha hp hnf hne).of_eraseCyclicSets hw

/-- **The gate G₂ of `frozen_kill_steps` along `Env.CyclicSetsEq`**. -/
theorem Env.FksViewKillProt.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.FksViewKillProt D Δ Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.FksViewKillProt D Δ Γ Ω' := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hvis ho hh ha hf
  obtain ⟨w₀, hr₀, hw⟩ := heq.read_MB hr
  rw [heq.hidden] at hh ha
  rw [(heq.hctx Γ)]
  exact (h π_b ℓ α₀ a τ_p_0 τ_p w₀ hr₀ (fun hv => hvis ((heq.visiblePath_iff π_b).mp hv))
    ((heq.outsideCurFrame_iff π_b).mpr ho) hh ha hf).of_eraseCyclicSets hw

/-- `fks_view_all` along `Env.CyclicSetsEq` (round m22b, w1; as `Env.FksViewKillProt`). -/
theorem Env.FksViewAll.of_cyclicSetsEq_m22b {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.FksViewAll D Δ Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.FksViewAll D Δ Γ Ω' := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hvis hh ha hf
  obtain ⟨w₀, hr₀, hw⟩ := heq.read_MB hr
  rw [heq.hidden] at hh
  rw [(heq.hctx Γ)]
  exact (h π_b ℓ α₀ a τ_p_0 τ_p w₀ hr₀ (fun hv => hvis ((heq.visiblePath_iff π_b).mp hv))
    hh ha fun hi => hf (hi.of_cyclicSetsEq heq)).of_eraseCyclicSets hw

/-- `fks_view_hid` (F‴ₕ) along `Env.CyclicSetsEq` (round m114D; as `Env.FksViewKillProt`). -/
theorem Env.FksViewHidUnprot_m112D.of_cyclicSetsEq_m114D {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hvis hne hnp
  obtain ⟨w₀, hr₀, hw⟩ := heq.read_MB hr
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω :=
    Env.prot_congr rfl heq.hidden (by simp only [Env.anchors, heq.folds])
  have hnp' : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain π_b α₀) ∨
      (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain π_b a) :=
    hnp.imp
      (fun ⟨hh, hp, hf⟩ => ⟨heq.hidden ▸ hh, hP ▸ hp, fun hi => hf (hi.of_cyclicSetsEq heq)⟩)
      (fun ⟨hh, hp, hf⟩ => ⟨heq.hidden ▸ hh, hP ▸ hp, fun hi => hf (hi.of_cyclicSetsEq heq)⟩)
  rw [(heq.hctx Γ)]
  exact (h π_b ℓ α₀ a τ_p_0 τ_p w₀ hr₀ (fun hv => hvis ((heq.visiblePath_iff π_b).mp hv))
    hne hnp').of_eraseCyclicSets hw

/-- **`dead_forms_outer` along `Env.CyclicSetsEq`** (R27.27 §2, kit elimination): the subjects
    agree up to cyclic sets, which neither the forms (`HasType.of_eraseCyclicSets`) nor the classes
    (hidden lifetimes, anchors, frames) read. -/
theorem Env.DeadFormsOuter.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.DeadFormsOuter D Δ Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.DeadFormsOuter D Δ Γ Ω' := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hfold ho
  obtain ⟨w₀, hr₀, hw⟩ := heq.read_deadMB hr
  rcases h π_b ℓ α₀ τ_p_0 τ_p w₀ hr₀ (fun hi => hfold (hi.of_cyclicSetsEq heq))
      ((heq.outsideCurFrame_iff π_b).mpr ho) with hf | hf
  · rw [(heq.hctx Γ)]
    exact .inl (hf.of_eraseCyclicSets hw)
  · exact .inr (by rwa [heq.frz_eq Γ])

/-- `Env.EntersPinnedContent` along `Env.CyclicSetsEq` (from `Ω'` back to `Ω`). -/
private theorem Env.EntersPinnedContent.of_cyclicSetsEq {Ω Ω' : Env}
    (heq : Env.CyclicSetsEq Ω Ω') {π : Path} (h : Ω'.EntersPinnedContent π) :
    Ω.EntersPinnedContent π := by
  obtain ⟨b, root', P₁, e, P₂, u, hb', hP, hrd, hu⟩ := h
  have hb := congrArg (fun E => E.bindings[π.pos]?) heq
  simp only [Env.eraseCyclicSets_bindings, List.getElem?_map, hb', Option.map_some] at hb
  obtain ⟨⟨b₀, root⟩, hroot, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  obtain ⟨u₀, hr₀, hue⟩ := hrd.cyclicSetsEq he.symm
  refine ⟨b₀, root, P₁, e, P₂, u₀, hroot, hP, hr₀, ?_⟩
  rcases hu with ⟨ℓ, α₀, β, τ_p_0, τ_p, τ_c, v, rfl⟩ | ⟨ℓ, Α_c, β, τ_p_0, τ_c_0, τ_p, τ_c, v, rfl⟩
  · simp only [Value.eraseCyclicSets] at hue
    obtain ⟨_, rfl, -⟩ := Value.eq_pinnedMutBorrow_of_eraseCyclicSets hue.symm
    exact .inl ⟨_, _, _, _, _, _, _, rfl⟩
  · simp only [Value.eraseCyclicSets] at hue
    obtain ⟨_, _, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hue.symm
    exact .inr ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- **`pinned_dead_forms` along `Env.CyclicSetsEq`** (R27.27 §2, kit elimination). -/
theorem Env.PinnedDeadForms.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.PinnedDeadForms D Δ Γ Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.PinnedDeadForms D Δ Γ Ω' := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hent hα hfold
  obtain ⟨w₀, hr₀, hw⟩ := heq.read_deadMB hr
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω :=
    Env.prot_congr rfl heq.hidden (by simp only [Env.anchors, heq.folds])
  rw [hP, heq.hidden] at hα
  rw [(heq.hctx Γ)]
  exact (h π_b ℓ α₀ τ_p_0 τ_p w₀ hr₀ (hent.of_cyclicSetsEq heq) hα
    (fun hi => hfold (hi.of_cyclicSetsEq heq))).of_eraseCyclicSets hw

/-- **`dead_forms` along `Env.CyclicSetsEq`** with no held value (R27.27 §2, kit elimination): the
    subjects, their binders and frames agree, the BC views agree (`Env.CyclicSetsEq.toBC`), and the
    forms do not read cyclic sets. -/
theorem Env.DeadForms.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Env.DeadForms D Δ Γ [] Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.DeadForms D Δ Γ [] Ω' := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hnh hfold Γ' hle hE hH
  obtain ⟨w₀, hr₀, hw⟩ := heq.read_deadMB hr
  have hnh₀ : Env.NamedOrHeldAt [] Ω π_b := by
    rcases hnh with hlt | ⟨hcur, x, u, hb'⟩
    · exact .inl hlt
    · refine .inr ⟨fun ho => hcur ((heq.outsideCurFrame_iff π_b).mp ho), ?_⟩
      have hb := congrArg (fun E => E.bindings[π_b.pos]?) heq
      simp only [Env.consAnonList] at hb' ⊢
      simp only [Env.eraseCyclicSets_bindings, List.getElem?_map, hb', Option.map_some] at hb
      obtain ⟨⟨b₀, root⟩, hroot, he⟩ := Option.map_eq_some_iff.mp hb
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact ⟨x, root, hroot⟩
  have hE₀ : BC.Env.Endable D Δ.toBC Γ' Ω.toBC := by
    rwa [heq.toBC]
  change HasType D Δ (Env.hctx Γ' Ω') ∅ w τ_p
  rw [(heq.hctx Γ')]
  exact (h π_b ℓ α₀ τ_p_0 τ_p w₀ hr₀ hnh₀ (fun hi => hfold (hi.of_cyclicSetsEq heq)) Γ' hle hE₀
    hH).of_eraseCyclicSets hw

/-- **The kit along `Env.CyclicSetsEq`** (Reorg-EnlargeCyclicSets): the reads agree up to the
    stored cyclic sets, which no conjunct reads. -/
private theorem Env.SimKitB.of_cyclicSetsEq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (hk : Env.SimKitB D Δ Γ Ω) (heq : Env.CyclicSetsEq Ω Ω')
    (hpmb : Env.PmbAnchorsHidden Γ Ω') : Env.SimKitB D Δ Γ Ω' := by
  refine ⟨hpmb, fun hr => ?_⟩
  obtain ⟨vs', hx⟩ := heq.symm.read_adt hr
  exact hk.phiFoldExists hx

/-- Proof-only (round m12, `reports/bc3-w1-m12.md`; round m98I: on the stored outer-frame clauses
    `Env.LoansLandedOuter` / `Env.PromiseLandedOuter` instead of the full old ones): **the landing and
    promise transports along `Env.CyclicSetsEq`** (values equal up to the stored cyclic sets). Proved downstream, where the
    node-map landing kit lives (`Env.cyclicSetsLandingKit_m12`, `Rvalue/RvalueBorrowSim.lean`), and
    passed to the enlargement steps (this module is upstream of that kit). Round m252B (m238I's
    R2): also the member fact `outer_unexposed` (`Env.MembersUnexposed_m210C`, the field
    `outerUnexposed` of `Env.SimInvariant`) along `Env.CyclicSetsEq`, proved there by the same
    exposure pull-back. Round m354A: also the stored clause `outer_nf_syn`
    (`Env.OuterNFSyn_m349I`, syntactic: the node map keeps spines, activated content and folds).
    Round m367B: also the stored clause `outer_mb_syn` (`Env.OuterMbSyn_m353I`, likewise). -/
def Env.CyclicSetsLandingKit (D : BC.DeclCtx) : Prop :=
  ∀ {Γ : BC.LftCtx} {Ω Ω' : Env}, Env.CyclicSetsEq Ω Ω' →
    (Env.LoansLandedOuter D Γ Ω → Env.LoansLandedOuter D Γ Ω') ∧
    (Env.PromiseLandedOuter D Γ Ω → Env.PromiseLandedOuter D Γ Ω') ∧
    (Env.MembersUnexposed_m210C D Γ Ω → Env.MembersUnexposed_m210C D Γ Ω') ∧
    (Env.OuterNFSyn_m349I Γ Ω → Env.OuterNFSyn_m349I Γ Ω') ∧
    (Env.OuterMbSyn_m353I Γ Ω → Env.OuterMbSyn_m353I Γ Ω')

/-- **`Γ ⊢ Ω ≈_cyclic Ω'` preserves the simulation invariant** and the BC view,
    provided the new members of every anchor's set are covered at that anchor in
    `Ω` (`Env.EnlargeCovered`). -/
theorem EnlargeCyclicSets.preserves_simInvariant_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : EnlargeCyclicSets Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : Env.EnlargeCovered (Env.hctx Γ Ω) Ω Ω')
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  have hvf₀ := hinv.varFrozen
  have hk₀ : Env.SimKitB D Δ Γ Ω := hinv.kitB
  have haa := hinv.anchorsAcyclic
  have hp2 := hinv.hiddenPinned2
  have hf2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.fks2
  have hdo₀ : Env.DeadFormsOuter D Δ Γ Ω := hinv.deadFormsOuter
  have hksO : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
  have hksV : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
  have hksH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH
  have hfva₀ : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
  have hll₀ : Env.LoansLandedOuter D Γ Ω := by simpa [Env.consAnonList] using hinv.loansLandedOuter
  have hpli₀ : Env.PromiseLandedOuter D Γ Ω := by
    simpa [Env.consAnonList] using hinv.promiseLandedOuter
  have hou₀ : Env.MembersUnexposed_m210C D Γ Ω := by
    simpa [Env.consAnonList] using hinv.outerUnexposed
  have hnf₀ : Env.OuterNFSyn_m349I Γ Ω := by
    simpa [Env.consAnonList] using hinv.outerNFSyn
  have hmb₀ : Env.OuterMbSyn_m353I Γ Ω := by
    simpa [Env.consAnonList] using hinv.outerMbSyn
  have hrb₀ : Env.RbHiddenEq Ω := by
    simpa [Env.consAnonList] using hinv.rbHiddenEq
  have hup₀ : Env.UpWf Γ Ω := by
    simpa [Env.consAnonList] using hinv.upWf
  have hp2V₀ : Env.CurHiddenPinned2V Γ Ω := by
    simpa [Env.consAnonList] using hinv.curHiddenPinned2V
  obtain ⟨⟨hwf, hanon, hfrozen, hanch⟩, hclosed, hacyc, hhw, hpin, hlinks, hfks, horc, hac⟩ := hinv
  have heq := h.cyclicSetsEq
  have hkT : Env.SimKitB D Δ Γ Ω' :=
    hk₀.of_cyclicSetsEq heq (hk₀.pmbAnchorsHidden.enlargeCyclicSets h)
  have hwf' : Env.WellFormedAndLive D Δ Γ Ω := hwf
  have hagree := (h.readsBack_agree hwf'.cyclicSetsAgree
    (fun h₁ h₂ h₃ h₄ => hwf'.loanUnique h₁ h₂ h₃ h₄)
    (fun h₁ h₂ h₃ h₄ => hwf'.borrowUnique h₁ h₂ h₃ h₄)).2
  have hclosed' : Env.ClosedCycles Ω := hclosed
  have hacyc' : Ω.BorrowDepAcyclic := hacyc
  have hhw' : Env.HiddenWf Γ Ω := hhw
  refine ⟨Env.SimInvariant.PreFlip.toSimBO_m90I (hhh := Env.HeldHiddenWf.nil _)
    (hlo := by simpa [Env.consAnonList] using (hcsk heq).1 hll₀)
    (hplo := by simpa [Env.consAnonList] using (hcsk heq).2.1 hpli₀)
    /- round m252B: `outer_unexposed` along `Env.CyclicSetsEq` (the kit's third half) -/
    (hou := by simpa [Env.consAnonList] using (hcsk heq).2.2.1 hou₀)
    /- round m354A: `outer_nf_syn` along `Env.CyclicSetsEq` (the kit's fourth half) -/
    (hnf := by simpa [Env.consAnonList] using (hcsk heq).2.2.2.1 hnf₀)
    (hmb := by simpa [Env.consAnonList] using (hcsk heq).2.2.2.2 hmb₀)
    /- round m418B: `rb_hidden_eq` (the reserved borrows and the hidden lifetimes are kept) -/
    (hrb := by simpa [Env.consAnonList] using hrb₀.of_cyclicSetsEq heq)
    (hpin2V := by simpa [Env.consAnonList] using hp2V₀.of_cyclicSetsEq heq)
    (hvf := by
      simpa [Env.consAnonList] using
        (show Env.VarPayloadsFrozen Γ Ω by simpa [Env.consAnonList] using hvf₀).of_cyclicSetsEq heq)
    (hk := hkT)
    (hkh := ⟨hkT.pmbAnchorsHidden, hkT.phiFoldExists,
      .of_deadFormsOuter (hdo₀.of_cyclicSetsEq heq)⟩)
    (hfva := by simpa only [Env.consAnonList_nil] using hfva₀.of_cyclicSetsEq_m114D heq)
    ⟨⟨?_, by
      change Env.AnonDroppable D Δ (Env.hctx Γ Ω') Ω'
      rw [(heq.hctx Γ)]
      exact hanon.of_cyclicSetsEq heq, (hfrozen.stored.of_cyclicSetsEq heq).toOuterFrozen
        (Env.hctx_frozen_le_of_eq (heq.hctx Γ)), hanch.of_cyclicSetsEq heq⟩,
    ?_, ?_,
    hhw'.of_cyclicSetsEq heq, hpin.of_cyclicSetsEq heq, hlinks.of_cyclicSetsEq heq,
    hfks.of_cyclicSetsEq_nil heq, horc.of_cyclicSetsEq heq,
    Env.AnchorsContained.of_cyclicSetsEq (Ω := Ω) hac heq,
    Env.HiddenPinned2W.ofReal (hp2.real.of_cyclicSetsEq heq),
    haa.of_anchors_eq (by simp only [Env.consAnonList_nil, Env.anchors, heq.folds]),
    Env.FrozenKillSteps2W.ofReal (hf2.of_cyclicSetsEq_nil heq),
    hup₀.of_cyclicSetsEq heq⟩
    (hks := ⟨by
        rw [Env.consAnonList_nil]
        exact hksO.of_cyclicSetsEq heq,
      by
        rw [Env.consAnonList_nil]
        exact hksV.of_cyclicSetsEq heq,
      by
        rw [Env.consAnonList_nil]
        exact hksH.of_cyclicSetsEq heq⟩),
    heq.toBC.symm⟩
  case refine_1 => exact h.preserves_wellFormedAndLive hwf' hcov
  case refine_2 => exact hclosed'.of_cyclicSetsEq heq hagree
  case refine_3 =>
    exact Env.BorrowBound.acyclic_of_origin
      (Env.BorrowBound.enlargeCyclicSets h (Env.borrowBound_self Ω)) hacyc'

/-- `EnlargeCyclicSets.preserves_simInvariant_hctx` with the coverage in
    `Γ ∪ {hidden(Ω), ∅}`. -/
theorem EnlargeCyclicSets.preserves_simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : EnlargeCyclicSets Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : Env.EnlargeCovered (Γ.extend Ω.hidden []) Ω Ω')
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  h.preserves_simInvariant_hctx hinv hcov.toHctx

/-- The direct-step form of `EnlargeCyclicSets.preserves_simInvariant_hctx`. -/
theorem DirectEnlargeCyclicSets.preserves_simInvariant_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : DirectEnlargeCyclicSets Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : Env.EnlargeCovered (Env.hctx Γ Ω) Ω Ω')
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (EnlargeCyclicSets.single h).preserves_simInvariant_hctx hinv hcov

/-- The direct-step form of `EnlargeCyclicSets.preserves_simInvariant`. -/
theorem DirectEnlargeCyclicSets.preserves_simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : DirectEnlargeCyclicSets Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : Env.EnlargeCovered (Γ.extend Ω.hidden []) Ω Ω')
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (EnlargeCyclicSets.single h).preserves_simInvariant hinv hcov

/-- The direct-step form of `EnlargeCyclicSets.preserves_wellFormedAndLive`. -/
theorem DirectEnlargeCyclicSets.preserves_wellFormedAndLive {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {ad : Bool}
    (h : DirectEnlargeCyclicSets Γ Ω Ω') (hwf : Env.WellFormedAndLive D Δ Γ Ω ad)
    (hcov : Env.EnlargeCovered (Γ.extend Ω.hidden []) Ω Ω') :
    Env.WellFormedAndLive D Δ Γ Ω' ad :=
  (EnlargeCyclicSets.single h).preserves_wellFormedAndLive hwf hcov.toHctx

/-- A set of lifetimes valid in `Γ` is valid in `Γ^Ω`. -/
private theorem liveOpt_extend {Γ : LftCtx} {Ω : Env} {Α : BC.LftSet}
    (h : ∀ γ ∈ Α, BC.LftValid Γ γ) : ∀ γ ∈ Α, BC.LftValid (Env.hctx Γ Ω) γ := by
  rintro (_ | γ) hγ
  · exact Or.inl rfl
  · exact BC.LftValid.hctx_iff.mpr (BC.LftValid_some.mpr
      ((BC.LftCtx.extend_nil_live Γ _ γ).2 (Or.inl (BC.LftValid_some.mp (h _ hγ)))))

/-- EnlargeCyclicSets-Mutable preserves the simulation invariant when every new
    member of the pair's set is covered at the cyclic mutable loan (the anchor),
    i.e. lies below a live member of `Ω.alphaAt Γ π_l`. The coverage may also be given in
    `Γ ∪ {hidden(Ω), ∅}` (`DirectEnlargeCyclicSets.mutable_preserves_simInvariantH`). -/
theorem DirectEnlargeCyclicSets.mutable_preserves_simInvariant {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τ_s : List BC.Ty} {v_c : Value}
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hsub : Α_c ⊆ Α'_c) (hvalid : ∀ γ ∈ Α'_c, BC.LftValid Γ γ)
    (hwb : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁)
    (hwl : EnvWrite Ω₁ π_l (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : ∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
      ∃ x ∈ Ω.alphaAt Γ π_l, LftLe Γ (some γ) x ∧ ¬ LftDead Γ x)
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := hinv.hiddenWf.not_live
  exact (DirectEnlargeCyclicSets.mutable hb hl hsub (liveOpt_extend hvalid) hwb
    hwl).preserves_simInvariant hinv
    ((DirectEnlargeCyclicSets.mutable_facts hb hl hsub hwb hwl).2 fun γ hγ hn =>
      (Env.alphaAt_coversExtend hX Ω π_l).cover hX (BC.LftValid_some.mp (hvalid _ hγ))
        (hcov γ hγ hn))

/-- EnlargeCyclicSets-Reserved preserves the simulation invariant when every new
    member of the pair's set is covered at the cyclic reserved borrow (the anchor),
    i.e. lies below a live member of `filterLe β₀ (Ω.alphaAt Γ π_b)`. The coverage may also
    be given in `Γ ∪ {hidden(Ω), ∅}`
    (`DirectEnlargeCyclicSets.reserved_preserves_simInvariantH`). -/
theorem DirectEnlargeCyclicSets.reserved_preserves_simInvariant {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Ty} {τ_s τ'_s : List BC.Ty} {v_c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hsub : Α_c ⊆ Α'_c) (hvalid : ∀ γ ∈ Α'_c, BC.LftValid Γ γ)
    (hwl : EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : ∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
      ∃ x ∈ BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π_b),
        LftLe Γ (some γ) x ∧ ¬ LftDead Γ x)
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := hinv.hiddenWf.not_live
  exact (DirectEnlargeCyclicSets.reserved hl hb hsub (liveOpt_extend hvalid) hwl
    hwb).preserves_simInvariant hinv
    ((DirectEnlargeCyclicSets.reserved_facts hl hb hsub hwl hwb).2 fun γ hγ hn =>
      ((Env.alphaAt_coversExtend hX Ω π_b).filterLe hX β₀).cover hX
        (BC.LftValid_some.mp (hvalid _ hγ))
        (hcov γ hγ hn))

/-- `DirectEnlargeCyclicSets.mutable_preserves_simInvariant` with the coverage in
    `Γ ∪ {hidden(Ω), ∅}`, where place evaluation computes the index. -/
theorem DirectEnlargeCyclicSets.mutable_preserves_simInvariantH {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τ_s : List BC.Ty} {v_c : Value}
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hsub : Α_c ⊆ Α'_c) (hvalid : ∀ γ ∈ Α'_c, BC.LftValid (Γ.extend Ω.hidden []) γ)
    (hwb : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁)
    (hwl : EnvWrite Ω₁ π_l (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : ∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
      ∃ x ∈ Ω.alphaAt (Γ.extend Ω.hidden []) π_l, LftLe (Γ.extend Ω.hidden []) (some γ) x ∧
        ¬ LftDead (Γ.extend Ω.hidden []) x)
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (DirectEnlargeCyclicSets.mutable hb hl hsub (fun γ hγ => BC.LftValid.hctx_iff.mpr (hvalid γ hγ))
    hwb hwl).preserves_simInvariant hinv
    ((DirectEnlargeCyclicSets.mutable_facts hb hl hsub hwb hwl).2 hcov)

/-- `DirectEnlargeCyclicSets.reserved_preserves_simInvariant` with the coverage in
    `Γ ∪ {hidden(Ω), ∅}`, where place evaluation computes the index. -/
theorem DirectEnlargeCyclicSets.reserved_preserves_simInvariantH {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Ty} {τ_s τ'_s : List BC.Ty} {v_c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hsub : Α_c ⊆ Α'_c) (hvalid : ∀ γ ∈ Α'_c, BC.LftValid (Γ.extend Ω.hidden []) γ)
    (hwl : EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : ∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
      ∃ x ∈ BC.LftSet.filterLe (Γ.extend Ω.hidden []) (some β₀)
          (Ω.alphaAt (Γ.extend Ω.hidden []) π_b),
        LftLe (Γ.extend Ω.hidden []) (some γ) x ∧ ¬ LftDead (Γ.extend Ω.hidden []) x)
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (DirectEnlargeCyclicSets.reserved hl hb hsub (fun γ hγ => BC.LftValid.hctx_iff.mpr (hvalid γ hγ))
    hwl hwb).preserves_simInvariant hinv
    ((DirectEnlargeCyclicSets.reserved_facts hl hb hsub hwl hwb).2 hcov)

/-- `DirectEnlargeCyclicSets.mutable_preserves_simInvariantH` with the coverage in
    `Env.hctx Γ Ω`. -/
theorem DirectEnlargeCyclicSets.mutable_preserves_simInvariantW {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {α β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τ_s : List BC.Ty} {v_c : Value}
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τ_s))
    (hsub : Α_c ⊆ Α'_c) (hvalid : ∀ γ ∈ Α'_c, BC.LftValid (Env.hctx Γ Ω) γ)
    (hwb : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α'_c β τ_p_0 τ_p τ_c_0 τ_c v_c) Ω₁)
    (hwl : EnvWrite Ω₁ π_l (.cyclicMutLoan vis ℓ Α'_c α τ_f τ_s) Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : ∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
      ∃ x ∈ Ω.alphaAt (Env.hctx Γ Ω) π_l, LftLe (Env.hctx Γ Ω) (some γ) x ∧
        ¬ LftDead (Env.hctx Γ Ω) x)
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (DirectEnlargeCyclicSets.mutable hb hl hsub hvalid
    hwb hwl).preserves_simInvariant_hctx hinv
    ((DirectEnlargeCyclicSets.mutable_facts hb hl hsub hwb hwl).2 hcov)

/-- `DirectEnlargeCyclicSets.reserved_preserves_simInvariantH` with the coverage in
    `Env.hctx Γ Ω`. -/
theorem DirectEnlargeCyclicSets.reserved_preserves_simInvariantW {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Ty} {τ_s τ'_s : List BC.Ty} {v_c : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τ'_s))
    (hsub : Α_c ⊆ Α'_c) (hvalid : ∀ γ ∈ Α'_c, BC.LftValid (Env.hctx Γ Ω) γ)
    (hwl : EnvWrite Ω π_l (.cyclicResLoan vis ℓ Α'_c β₀ β τ_f τ_s v_c) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.cyclicResBorrow ℓ Α'_c β₀ β_b τ_b_0 τ_b τ_p τ'_s) Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hcov : ∀ γ, some γ ∈ Α'_c → some γ ∉ Α_c →
      ∃ x ∈ BC.LftSet.filterLe (Env.hctx Γ Ω) (some β₀)
          (Ω.alphaAt (Env.hctx Γ Ω) π_b),
        LftLe (Env.hctx Γ Ω) (some γ) x ∧ ¬ LftDead (Env.hctx Γ Ω) x)
    (hcsk : Env.CyclicSetsLandingKit D := by assumption) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (DirectEnlargeCyclicSets.reserved hl hb hsub hvalid
    hwl hwb).preserves_simInvariant_hctx hinv
    ((DirectEnlargeCyclicSets.reserved_facts hl hb hsub hwl hwb).2 hcov)

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ReorgBorrowGraph
public import BorrowCheck.BC.Proofs.Basic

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
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan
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

/-! ### Forgettability ignores stored cyclic sets -/

private theorem Forgettable.of_eraseCyclicSets_aux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) :
    ∀ (v' : Value), v'.eraseCyclicSets = v.eraseCyclicSets →
      Forgettable D Δ Γ Α inside v' := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Α inside v _ =>
      ∀ (v' : Value), v'.eraseCyclicSets = v.eraseCyclicSets →
        Forgettable D Δ Γ Α inside v')
  case literalValue => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr =>
      intro Α inside v f τs τ_fn τ_fn_0 hv v' he
      subst hv
      exact .fnPtr (Value.eq_fnPtr_of_eraseCyclicSets he)
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case ifThenElse =>
      intro Α inside source c s b τ_i_0 τ hv hf hτ ih v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he
      exact .ifThenElse rfl (ih _ hu) hτ
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case deadMutBorrowValue => intros; trivial
  case deadShrBorrowValue => intros; trivial
  case mutBorrowDeadRight => intros; trivial
  case shrBorrowDeadRight => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case variants => intros; trivial
  case consVariants | variantsCons | variantsAdt => intros; trivial
  case variants =>
      intro Α inside v T n τs vs V hv hf hbc ih v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_variants_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .variants rfl (fun k hk => ih k (by omega) _ (hget k hk (by omega))) hbc
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case activatedResLoanLeft => intros; trivial
  case activatedResBorrowLeft => intros; trivial
  case activatedResLoanRight => intros; trivial
  case activatedResBorrowRight => intros; trivial
  case var =>
      intro Α inside v c name hv hf v' he
      subst hv
      obtain ⟨u, rfl, -⟩ := Value.eq_var_of_eraseCyclicSets he
      exact .var rfl hf
  case lit =>
      intro Α inside v q l hv v' he
      subst hv
      exact .lit (Value.eq_lit_of_eraseCyclicSets he)
  case deadMutBorrow =>
      intro Α inside v β τ_p_0 τ_p τ_c_0 τ_c v? hv hf v' he
      subst hv
      cases v? with
      | none =>
          obtain rfl := Value.eq_deadMutBorrow_of_eraseCyclicSets
            (by simpa only [Value.eraseCyclicSets] using he)
          exact .deadMutBorrow rfl hf
      | some c =>
          obtain ⟨u, rfl, -⟩ := Value.eq_deadMutBorrowSome_of_eraseCyclicSets
            (by simpa only [Value.eraseCyclicSets] using he)
          exact .deadMutBorrow rfl hf
  case mutLoan =>
      intro Α inside v vis ℓ β₀ β τ_f τs hv hf v' he
      subst hv
      exact .mutLoan (Value.eq_mutLoan_of_eraseCyclicSets he) hf
  case cyclicMutLoan =>
      intro Α inside v vis ℓ Α_c β τ_f τs hv hf v' he
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he
      exact .cyclicMutLoan rfl hf
  case cyclicMutBorrow =>
      intro Α inside v c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c hv hs hf v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he
      exact .cyclicMutBorrow rfl hs hf
  case virtualMutLoan =>
      intro Α inside v c β₀ β τ_f τs hv hf hc ih v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he
      exact .virtualMutLoan rfl hf (ih _ hu)
  case fakeMutLoan =>
      intro Α inside v c β hv hd hc ih v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he
      exact .fakeMutLoan rfl hd (ih _ hu)
  case shrLoan =>
      intro Α inside v c vis ℓ β hv hcond hc ih v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he
      exact .shrLoan rfl hcond (ih _ hu)
  case shrBorrow =>
      intro Α inside v ℓ β₀ τ₀ β τ hv v' he
      subst hv
      exact .shrBorrow (Value.eq_shrBorrow_of_eraseCyclicSets he)
  case deadShrBorrow =>
      intro Α inside v β τ₀ τ v? hv v' he
      subst hv
      cases v? with
      | none =>
          obtain rfl := Value.eq_deadShrBorrow_of_eraseCyclicSets
            (by simpa only [Value.eraseCyclicSets] using he)
          exact .deadShrBorrow rfl
      | some c =>
          obtain ⟨u, rfl, -⟩ := Value.eq_deadShrBorrowSome_of_eraseCyclicSets
            (by simpa only [Value.eraseCyclicSets] using he)
          exact .deadShrBorrow rfl
  case resBorrow =>
      intro Α inside res v ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hv hf v' he
      subst hv
      exact .resBorrow (Value.eq_resBorrow_of_eraseCyclicSets he) hf
  case activatedResBorrow =>
      intro Α inside v c α β τ_p τ_f hv hf hc ih v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he
      exact .activatedResBorrow rfl hf (ih _ hu)
  case cyclicResBorrow =>
      intro Α inside v ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs hv hf v' he
      subst hv
      obtain ⟨Α', rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he
      exact .cyclicResBorrow rfl hf
  case resLoan =>
      intro Α inside v c res vis ℓ α₀ β₀ α β τ_p τ_f τs hv hs hc hf ih v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he
      exact .resLoan rfl (by rwa [Value.toBC_eq_of_eraseCyclicSets hu]) (ih _ hu) hf
  case activatedResLoan =>
      intro Α inside v c α β τ_p τ_c τ_f hv hf hc ih v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he
      exact .activatedResLoan rfl hf (ih _ hu)
  case cyclicResLoan =>
      intro Α inside v c vis ℓ Α_c β₀ β τ_f τs hv hf v' he
      subst hv
      obtain ⟨Α', u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets he
      exact .cyclicResLoan rfl hf
  case box =>
      intro Α inside v c hv hc ih v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he
      exact .box rfl (ih _ hu)
  case bot =>
      intro Α inside v c τ hv v' he
      subst hv
      obtain ⟨c', rfl⟩ := Value.eq_botOpt_of_eraseCyclicSets he
      exact .bot rfl
  case tuple =>
      intro Α inside v vs hv hc ih v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .tuple rfl (fun i hi => ih i (by omega) _ (hget i hi (by omega)))
  case mutBorrow =>
      intro Α inside v c ℓ β₀ β τ_p_0 τ_p hv hs hc ih v' he
      subst hv
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he
      exact .mutBorrow rfl (by rwa [Value.toBC_eq_of_eraseCyclicSets hu]) (ih _ hu)
  case adt =>
      intro Α inside v T T_d n cons αs τs vs hv hd hcons hlenτ hn hlenvs hfold hc ih v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .adt rfl hd hcons hlenτ hn (by omega) hfold
        (fun k hk => ih k (by omega) _ (hget k hk (by omega)))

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
  | @deadMutBorrow _ _ _ _ _ _ _ _ _ _ _ v? hv hτ hα hpromise hcurrent =>
      intro v' he
      subst hv
      cases v? with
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
      cases v? with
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
  | adt hv hτ hd hlenα hlenτ hcompat hm hfield hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .adt rfl hτ hd hlenα hlenτ hcompat hm hfield (by omega)
        (fun k hk => ih k (by omega) _ (hget k hk (by omega)))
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
  | variantsAdt hv hτ hd hlenα hlenτ hcompat hn hσ hlen _ ih =>
      intro v' he
      subst hv
      obtain ⟨us, rfl, hus⟩ := Value.eq_variants_of_eraseCyclicSets he
      obtain ⟨hlen', hget⟩ := Values.eraseCyclicSets_eq_getElem hus
      exact .variantsAdt rfl hτ hd hlenα hlenτ hcompat hn hσ (by omega)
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
    | adt T k cons αs τs vs =>
        simp only [Value.eraseCyclicSets] at he
        obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he
        obtain ⟨hlen, hget⟩ := Values.eraseCyclicSets_eq_getElem hus
        obtain ⟨⟨T_d, hd, hcons, hα, hτ, hk, hfields⟩, hwfs, hbs⟩ := hwf
        refine ⟨⟨T_d, hd, hcons, hα, hτ, hk, fun τf hτf => ?_⟩, ?_, hbs⟩
        case refine_1 =>
          obtain ⟨hl, hcompat, hty⟩ := hfields τf hτf
          refine ⟨by omega, fun i hi hi' => ?_, fun hc i hi hi' => ?_⟩
          case refine_1 =>
            exact (hcompat i (by omega) hi').of_eraseCyclicSets (hget i hi (by omega))
          case refine_2 =>
            exact (hty hc i (by omega) hi').of_eraseCyclicSets (hget i hi (by omega))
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
      conditionalAgreement := ?conditionalAgreement }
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
    have hew' := hew
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hew
    have hu : u.eraseCyclicSets = v_c.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using hew'
    have hA := hagree.1 hr hw
    subst hA
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, u, hw, hty.of_eraseCyclicSets hu⟩
  case cmbToCml =>
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨v, hv, he⟩ := back hr
    have he' := he
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨A, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets he.symm
    have hu : v_c.eraseCyclicSets = u.eraseCyclicSets := by
      simpa [Value.eraseCyclicSets] using he'
    obtain ⟨π_l, vis, α, τ_f, τs, hl, hty⟩ := hwf.cmbToCml hv
    obtain ⟨w, hw, hew⟩ := fwd hl
    simp only [Value.eraseCyclicSets] at hew
    obtain ⟨A', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets hew
    have hA := hagree.1 hw hr
    subst hA
    exact ⟨π_l, vis, α, τ_f, τs, hw, hty.of_eraseCyclicSets hu⟩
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
    exact ⟨π_b, β_b, τ_f_b₀, τ_f_b, τ_p, τ_s_b, hw, hty.of_eraseCyclicSets hu, hsub⟩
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
    exact ⟨π_l, vis, β_l, τ_f_l, τ_s_l, u, hw, hty.of_eraseCyclicSets hu, hsub⟩
  case sbToSl =>
    intro π_b ℓ α₀ τ₀ α τ hr
    obtain ⟨v, hv, he⟩ := back hr
    have hv' := Value.eq_shrBorrow_of_eraseCyclicSets he.symm
    subst hv'
    obtain ⟨π_l, vis, β, v_l, hl, hle, hss⟩ := hwf.sbToSl hv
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
theorem Env.WellFormed.of_enlarge {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (heq : Env.CyclicSetsEq Ω Ω') (hagree : Ω'.CyclicSetsAgree)
    (hgrow : Env.CyclicSetsGrow Ω Ω') (hcov : Env.EnlargeCovered Γ Ω Ω') :
    Env.WellFormed D Δ Γ Ω' ad :=
  hwf.of_cyclicSetsEq heq hagree (Env.bindingsWf_of_enlarge hwf.bindingsWf heq hgrow hcov)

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
  | .adt _ _ _ _ _ vs => by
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

/-- **`Γ ⊢ Ω ≈_cyclic Ω'` preserves the simulation invariant** and the BC view,
    provided the new members of every anchor's set are covered at that anchor in
    `Ω` (`Env.EnlargeCovered`). -/
theorem EnlargeCyclicSets.preserves_simInvariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} (h : EnlargeCyclicSets Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hcov : Env.EnlargeCovered Γ Ω Ω') :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  obtain ⟨⟨hwf, hanon, hfrozen⟩, hclosed, hacyc⟩ := hinv
  have heq := h.cyclicSetsEq
  have hwf' : Env.WellFormedAndLive D Δ Γ Ω := hwf
  have hagree := (h.readsBack_agree hwf'.cyclicSetsAgree
    (fun h₁ h₂ h₃ h₄ => hwf'.loanUnique h₁ h₂ h₃ h₄)
    (fun h₁ h₂ h₃ h₄ => hwf'.borrowUnique h₁ h₂ h₃ h₄)).2
  have hclosed' : Env.ClosedCycles Ω := hclosed
  have hacyc' : Ω.BorrowDepAcyclic := hacyc
  refine ⟨⟨⟨?_, hanon.of_cyclicSetsEq heq, hfrozen.of_cyclicSetsEq heq⟩, ?_, ?_⟩, heq.toBC.symm⟩
  case refine_1 => exact h.preserves_wellFormedAndLive hwf' hcov
  case refine_2 => exact hclosed'.of_cyclicSetsEq heq hagree
  case refine_3 =>
    exact Env.BorrowBound.acyclic_of_origin
      (Env.BorrowBound.enlargeCyclicSets h (Env.borrowBound_self Ω)) hacyc'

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
    member of the pair's set is covered at the cyclic mutable loan (the anchor),
    i.e. lies below a live member of `Ω.alphaAt Γ π_l`. -/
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
      ∃ x ∈ Ω.alphaAt Γ π_l, LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (DirectEnlargeCyclicSets.mutable hb hl hsub hvalid hwb hwl).preserves_simInvariant hinv
    ((DirectEnlargeCyclicSets.mutable_facts hb hl hsub hwb hwl).2 hcov)

/-- EnlargeCyclicSets-Reserved preserves the simulation invariant when every new
    member of the pair's set is covered at the cyclic reserved borrow (the anchor),
    i.e. lies below a live member of `filterLe β₀ (Ω.alphaAt Γ π_b)`. -/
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
        LftLe Γ (some γ) x ∧ ¬ LftDead Γ x) :
    Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC :=
  (DirectEnlargeCyclicSets.reserved hl hb hsub hvalid hwl hwb).preserves_simInvariant hinv
    ((DirectEnlargeCyclicSets.reserved_facts hl hb hsub hwl hwb).2 hcov)

end BorrowCheck.LLBCA

end

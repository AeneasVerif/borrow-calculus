/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserveB — bounded shared views ignore the
  stored cyclic sets (Lean-only proof device; the bounded copy of
  `SharedSubtypeVT.of_eraseCyclicSets`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeBounded

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem SharedSubtypeVTB.of_eraseCyclicSets_aux {U : List (Option Lifetime)}
    {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVTB U D Δ Γ m v τ) :
    ∀ (v' : Value), v'.eraseCyclicSets = v.eraseCyclicSets → SharedSubtypeVTB U D Δ Γ m v' τ := by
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
    (h : SharedSubtypeVTB U D Δ Γ m v τ)
    (he : v'.eraseCyclicSets = v.eraseCyclicSets) : SharedSubtypeVTB U D Δ Γ m v' τ :=
  SharedSubtypeVTB.of_eraseCyclicSets_aux h v' he

end BorrowCheck.LLBCA

end

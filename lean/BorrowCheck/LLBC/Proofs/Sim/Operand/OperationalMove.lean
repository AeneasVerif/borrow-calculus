module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelectedCycles
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Overwritable
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RvalueBorrowGraph

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Actual moveability transfers along a cycle-free occurrence. Retained
    payloads are checked by the source derivation, not inferred from typing. -/
theorem Moveable.toLLBC_no_cycle {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
    (hm : Moveable D Δ Ω v) :
    ∀ {Ω_l : LLBC.Env} {π : Path} {w : LLBC.Value},
      Ω.ClosedCycles → EnvToLLBC D Δ Ω Ω_l → EnvRead Ω π v →
      PathElem.cycle ∉ π.projs → ToLLBC D Δ v w → LLBC.Moveable Ω_l w := by
  induction hm with
  | ifThenElse hv hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      exact ih hc hEnv (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))
        (by simpa using hn) (ToLLBC.cases_iff.mp he)
  | lit hv =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact .lit he
  | fnPtr hv =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', hτs, rfl⟩ := he
      exact .fnPtr rfl
  | var hv hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih hc hEnv (hr.append (.var rfl rfl (.base rfl rfl))) (by simpa using hn) he
  | @tuple Ω v vs hv hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ws, rfl, he⟩ := he
      refine .tuple rfl ?_
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < vs.length := by simpa only [he.length_eq] using hi
      exact ih _ (List.getElem_mem hi') hc hEnv
        (hr.append (.fieldTuple rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl)))
        (by simpa using hn) (he.get hi' hi)
  | @adt Ω v Τ n cons αs τs vs _ _ _ hv hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', ws, rfl, hAnn, he⟩ := he
      refine .adt rfl ?_
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < vs.length := by simpa only [he.length_eq] using hi
      exact ih _ (List.getElem_mem hi') hc hEnv
        (hr.append (.fieldAdt rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl)))
        (by simpa using hn) (he.get hi' hi)
  | @variants Ω v Τ n τs vs V hv hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', ws, rfl, hAnn, he⟩ := he
      refine .adt rfl ?_
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < vs.length := by simpa only [he.length_eq] using hi
      exact ih _ (List.getElem_mem hi') hc hEnv
        (hr.append (.fieldVariants rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl)))
        (by simpa using hn) (he.get hi' hi)
  | mutBorrow hv =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨wc, rfl, he⟩ := he
      exact .mutBorrow rfl
  | pinnedMutBorrow hv =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨wc, rfl, he⟩ := he
      exact .mutBorrow rfl
  | @deadMutBorrow Ω v α τ_p_0 τ_p τ_c_0 τ_c ov hv hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ, rfl, he⟩ := he
          exact .bot rfl
      | some child =>
          rw [ToLLBC.cases_iff] at he
          exact ih child rfl hc hEnv
            (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl))) (by simpa using hn) he
  | cyclicMutBorrow hv =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ, wc, rfl, hAnn, he⟩ := he
      exact .cyclicMutBorrow rfl
  | resBorrow hv =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      obtain ⟨τ, rfl, hAnn⟩ := ToLLBC.cases_iff.mp he
      exact .resBorrow rfl
  | cyclicResBorrow hv =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      obtain ⟨τ, rfl, hAnn⟩ := ToLLBC.cases_iff.mp he
      exact .cyclicResBorrow rfl
  | activatedResBorrow hv hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih hc hEnv (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (by simpa using hn) he
  | activatedResLoan hv hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih hc hEnv (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (by simpa using hn) he
  | shrBorrow hv =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ, rfl, he⟩ := he
      exact .shrBorrow rfl
  | @deadShrBorrow Ω v α τ₀ τ ov hv hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ, rfl, he⟩ := he
          exact .bot rfl
      | some child =>
          rw [ToLLBC.cases_iff] at he
          exact ih child rfl hc hEnv
            (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl))) (by simpa using hn) he
  | box hv =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨id_box, wc, rfl, he⟩ := he
      exact .box rfl
  | @bot Ω v ov τ hv hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ, rfl, he⟩ := he
          exact .bot rfl
      | some child =>
          rw [ToLLBC.cases_iff] at he
          exact ih child rfl hc hEnv
            (hr.append (.bot rfl rfl (.base rfl rfl))) (by simpa using hn) he
  | fakeMutLoan hv hα hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih hc hEnv (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl))) (by simpa using hn) he
  | shrLoan hv hα hno hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨wc, rfl, he⟩ := he
      exact .shrLoan rfl (hno.toLLBC hEnv)
        (ih hc hEnv (hr.append (.shrLoan rfl rfl (.base rfl rfl))) (by simpa using hn) he)
  | cyclicMutLoan hv hα hLoan hcut hb hm ih =>
      intro Ω_l π w hc hEnv hr hn he
      subst hv
      exact (hn (hc.cml_has_cycle hr)).elim

theorem Moveable.toLLBC_mutable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path} {v : Value}
    {w : LLBC.Value}
    (hm : Moveable D Δ Ω v) (hinv : LLBC.SimInv D Δ Γ Ω)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) (hp : Place Γ Ω p .mut v π)
    (he : ToLLBC D Δ v w) : LLBC.Moveable Ω_l w :=
  hm.toLLBC_no_cycle hinv.2 hEnv hp.read_at_output (hp.mutable_no_cycle hinv.2) he

end BorrowCheck.LLBCA

end

module

public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ZeroBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.BorrowDepOp

@[expose] public section

namespace BorrowCheck.LLBCA

theorem PlaceEval.read_at_output {Γ : BC.LftCtx} {Ω : Env}
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω π v P k v' π') (hr : EnvRead Ω π v) :
    EnvRead Ω π' v' := by
  induction hp with
  | ifThenElse hv hp ih =>
      subst hv
      exact ih (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))
  | enterReservedLoan hv hk hp ih =>
      subst hv
      exact ih (hr.append (.resLoan rfl rfl (.base rfl rfl)))
  | enterActivatedResLoan hv hp ih =>
      subst hv
      exact ih (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
  | enterActivatedResBorrow hv hp ih =>
      subst hv
      exact ih (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
  | cyclicResBorrow hv hp hk hl hi ih =>
      exact ih (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
  | base hP hv => subst hv; exact hr
  | derefBox hv hP hp ih =>
      subst hv
      exact ih (hr.append (.derefBox rfl rfl (.base rfl rfl)))
  | derefMutBorrow hv hP hk hp ih =>
      subst hv
      exact ih (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  | derefPinnedMutBorrow hv hP hk hp ih =>
      subst hv
      exact ih (hr.append (.pinnedMutBorrow rfl rfl (.base rfl rfl)))
  | derefMutBorrowDerefCapa hv hP hk hle hp ih =>
      subst hv
      exact ih (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  | derefShrBorrow hv hloan hk hp ih =>
      exact ih (hloan.append (.shrLoan rfl rfl (.base rfl rfl)))
  | enterSharedLoan hv hk hp ih =>
      subst hv
      exact ih (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
  | enterVirtualMutLoan hv hk hp ih =>
      subst hv
      exact ih (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl)))
  | enterFakeMutLoan hv hp ih =>
      subst hv
      exact ih (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
  | cyclicMutLoan hv hborrow hp ih =>
      exact ih (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  | enterVirtualBottom hv hp ih =>
      subst hv
      exact ih (hr.append (.bot rfl rfl (.base rfl rfl)))
  | enterDeadMutBorrow hv hp ih =>
      subst hv
      exact ih (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
  | enterDeadShrBorrow hv hp ih =>
      subst hv
      exact ih (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
  | fieldTuple hv hget hP hp ih =>
      subst hv
      exact ih (hr.append (.fieldTuple rfl hget rfl (.base rfl rfl)))
  | fieldAdt hv hget hP hp ih =>
      subst hv
      exact ih (hr.append (.fieldAdt rfl hget rfl (.base rfl rfl)))
  | fieldVariants hv hget hP hp ih =>
      subst hv
      exact ih (hr.append (.fieldVariants rfl hget rfl (.base rfl rfl)))

theorem Place.read_at_output {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place}
    {k : Capa} {v : Value} {π : Path} (hp : Place Γ Ω p k v π) :
    EnvRead Ω π v := by
  cases hp with
  | base hfind hlookup hp => exact hp.read_at_output (.base hlookup (.base rfl rfl))

theorem Copy.borrowBound {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} {R : LoanId → LoanId → Prop} (h : Copy D Δ Γ v w) :
    w.BorrowBound R := by
  apply w.borrowBound_of_reads
  intro P u u_c ℓ hr hid
  exact False.elim (h.noMutOrCyclicBorrow hr hid)

private theorem evalFields_borrowBound {R : LoanId → LoanId → Prop}
    {n : Nat} {vs : List Value} {Ωs : List Env}
    (hlen : vs.length = n) (henvs : Ωs.length = n + 1)
    (hstep : ∀ i (hi : i < n),
      (Env.consAnonList (vs.take i).reverse Ωs[i]).BorrowBound R →
      (Env.consAnon vs[i]
        (Env.consAnonList (vs.take i).reverse Ωs[i + 1])).BorrowBound R)
    (hstart : (Ωs[0]'(by omega)).BorrowBound R) :
    Values.BorrowBound R vs ∧ (Ωs[n]'(by omega)).BorrowBound R := by
  have hwalk : ∀ i (hi : i ≤ n),
      (Env.consAnonList (vs.take i).reverse Ωs[i]).BorrowBound R := by
    intro i hi
    induction i with
    | zero => exact hstart
    | succ i ih =>
        have hnext :
            (Env.consAnon vs[i]
              (Env.consAnonList (vs.take i).reverse Ωs[i + 1])).BorrowBound R :=
          hstep i (by omega) (ih (by omega))
        have htake : (vs.take (i + 1)).reverse = vs[i] :: (vs.take i).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          simp
        rw [htake]
        exact @hnext
  have hlast : (Env.consAnonList (vs.take n).reverse Ωs[n]).BorrowBound R :=
    hwalk n le_rfl
  have htake : vs.take n = vs := hlen ▸ (List.take_length (l := vs))
  rw [htake] at hlast
  obtain ⟨hvs, henv⟩ := Env.borrowBound_consAnonList_iff.mp hlast
  refine ⟨?_, henv⟩
  simpa only [Values.borrowBound_iff, List.mem_reverse] using hvs

/-- Actual operand evaluation only removes, relocates, copies, or retargets
    existing zero-distance dependency edges. -/
theorem EvalOp.borrowBound {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} {R : LoanId → LoanId → Prop}
    (he : EvalOp D Δ Γ Ω op v Ω') (hb : Ω.BorrowBound R) :
    (Env.consAnon v Ω').BorrowBound R := by
  induction he with
  | move hop hp hm hc hw =>
      apply Env.borrowBound_consAnon_iff.mpr
      exact ⟨hb.read hp.read_at_output,
        hb.write hw hp.read_at_output
          (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) trivial⟩
  | copy hop hp hc hout =>
      subst hout
      exact Env.borrowBound_consAnon_iff.mpr ⟨hc.borrowBound, hb⟩
  | lit hop hv hout | literalValue hop hv hout =>
      subst hv
      subst hout
      apply Env.borrowBound_consAnon_iff.mpr
      exact ⟨trivial, hb⟩
  | tuple hop hv henvs hfirst hlast hvalues hsteps ih =>
      subst hv
      obtain ⟨hvs, henv⟩ := evalFields_borrowBound hvalues henvs ih (hfirst ▸ hb)
      apply Env.borrowBound_consAnon_iff.mpr
      exact ⟨hvs, hlast ▸ henv⟩
  | cons hop hv henvs hfirst hdecl hn harity hwf hσ hlenf hcompat
      hvalues hsteps hlast ih =>
      subst hv
      obtain ⟨hvs, henv⟩ := evalFields_borrowBound hvalues henvs ih (hfirst ▸ hb)
      apply Env.borrowBound_consAnon_iff.mpr
      exact ⟨hvs, hlast ▸ henv⟩

end BorrowCheck.LLBCA

end

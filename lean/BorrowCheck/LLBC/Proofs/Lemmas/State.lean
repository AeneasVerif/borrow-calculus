module

public import BorrowCheck.LLBC.Proofs.Lemmas.Call
@[expose] public section

namespace BorrowCheck.LLBC

/-- A bottom with an exact annotation, beneath any number of shared loans. -/
def Value.LoanBot (τ : BC.Value) : Value → Prop
  | .bot τ' => τ' = τ
  | .shrLoan _ v => v.LoanBot τ
  | _ => False

def Env.LoanBot (τ : BC.Value) (Ω : Env) : Prop :=
  ∀ b v, .binding b v ∈ Ω.elems → v.LoanBot τ

theorem Value.LoanBot.layout {D : BC.DeclCtx} {τ : BC.Value} {v : Value}
    (h : v.LoanBot τ) : v.HasLayout D τ := by
  cases v with
  | bot τ' =>
      simp only [Value.LoanBot] at h
      subst τ'
      simp [Value.HasLayout, Value.layout]
  | shrLoan ℓ v =>
      simp only [Value.LoanBot] at h
      have hl := h.layout (D := D)
      simpa only [Value.HasLayout, Value.layout] using hl
  | lit | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | shrBorrow | box | adt | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | fnPtr =>
      simp only [Value.LoanBot] at h
termination_by sizeOf v

theorem Read.loanBot {τ : BC.Value} {v w : Value} {P : PathElems}
    (hr : Read v P w) (hv : v.LoanBot τ) : w.LoanBot τ := by
  induction hr with
  | base hp he => subst he; exact hv
  | shrLoan he hp hr ih =>
      subst he
      simp only [Value.LoanBot] at hv
      exact ih hv
  | derefBox he hp hr ih | mutBorrow he hp hr ih | cyclicMutBorrow he hp hr ih
  | resLoan he hp hr ih | cyclicResLoan he hp hr ih
  | fieldTuple he hg hp hr ih | fieldAdt he hg hp hr ih =>
      subst he
      simp only [Value.LoanBot] at hv

theorem Write.loanBot {τ : BC.Value} {v w v' : Value} {P : PathElems}
    (hw : Write v P w v') (hv : v.LoanBot τ) (hn : w.LoanBot τ) :
    v'.LoanBot τ := by
  induction hw with
  | base hp he => subst he; exact hn
  | shrLoan he hp ho hw ih =>
      subst he; subst ho
      simp only [Value.LoanBot] at hv ⊢
      exact ih hv hn
  | derefBox he hp ho hw ih | mutBorrow he hp ho hw ih | cyclicMutBorrow he hp ho hw ih
  | resLoan he hp ho hw ih | cyclicResLoan he hp ho hw ih
  | fieldTuple he hg hp ho hw ih | fieldAdt he hg hp ho hw ih =>
      subst he
      simp only [Value.LoanBot] at hv

theorem Env.LoanBot.lookup {τ : BC.Value} {Ω : Env} {i : Nat} {v : Value}
    (hΩ : Ω.LoanBot τ) (hl : Ω.lookup i = some v) : v.LoanBot τ := by
  cases hg : Ω.elems[i]? with
  | none => simp [Env.lookup, hg] at hl
  | some e =>
      cases e with
      | frame => simp [Env.lookup, hg] at hl
      | binding b w =>
          simp only [Env.lookup, hg, Option.bind_some, Option.some.injEq] at hl
          subst w
          exact hΩ b v (List.mem_of_getElem? hg)

theorem EnvRead.loanBot {τ : BC.Value} {Ω : Env} {π : Path} {v : Value}
    (hr : EnvRead Ω π v) (hΩ : Ω.LoanBot τ) : v.LoanBot τ := by
  cases hr with
  | base hl hr => exact hr.loanBot (hΩ.lookup hl)

theorem EnvWrite.loanBot {τ : BC.Value} {Ω Ω' : Env} {π : Path} {v : Value}
    (hw : EnvWrite Ω π v Ω') (hΩ : Ω.LoanBot τ) (hv : v.LoanBot τ) :
    Ω'.LoanBot τ := by
  cases hw with
  | @base root out hl hw he =>
      have ho := hw.loanBot (hΩ.lookup hl) hv
      subst Ω'
      cases hg : Ω.elems[π.pos]? with
      | none => simp [Env.lookup, hg] at hl
      | some e =>
          cases e with
          | frame => simp [Env.lookup, hg] at hl
          | binding b w =>
              simp only [Env.update, hg]
              intro b' v' hm
              rcases List.mem_or_eq_of_mem_set hm with hold | he
              · exact hΩ b' v' hold
              · cases he; exact ho

theorem Reorg.loanBot {D : BC.DeclCtx} {τ : BC.Value} {Ω Ω' : Env}
    (hr : Reorg D Ω Ω') (hΩ : Ω.LoanBot τ) : Ω'.LoanBot τ := by
  induction hr with
  | refl he => subst he; exact hΩ
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ (ih₁ hΩ)
  | shrLoan hr hw =>
      have hv := hr.loanBot hΩ
      simp only [Value.LoanBot] at hv
      exact hw.loanBot hΩ hv
  | shrLoanFresh hr hf hw =>
      apply hw.loanBot hΩ
      simpa only [Value.LoanBot] using hr.loanBot hΩ
  | shrBorrow hr hw =>
      have hv := hr.loanBot hΩ
      simp only [Value.LoanBot] at hv
  | mutBorrow hr hl hd ht hw hw'
  | mutBorrowCyclic hr hl hw ht he
  | cyclicMutBorrowEnd hr hl hd hw hw' =>
      have hv := hr.loanBot hΩ
      simp only [Value.LoanBot] at hv
  | resBorrow hr hb hd hw hw' | resBorrowCyclic hr hb hw he
  | cyclicResBorrowBreakCycle hr hb hd hw hw' | cyclicResBorrowEnd hr hb ht hw hw' =>
      have hv := hr.loanBot hΩ
      simp only [Value.LoanBot] at hv

theorem PlaceEval.loanBot {τ : BC.Value} {Ω : Env} {π π' : Path}
    {v w : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Ω π v P k w π') (hv : v.LoanBot τ) : w.LoanBot τ := by
  induction h with
  | base hp he hπ => subst he; exact hv
  | enterSharedLoan he hk h ih =>
      subst he
      simp only [Value.LoanBot] at hv
      exact ih hv
  | derefBox he hp h ih | derefMutBorrow he hp h ih
  | derefShrBorrow he hp hk hr h ih | cyclicMutLoan he hr h ih
  | cyclicResBorrow he hp hr h ih | enterReservedLoan he h ih
  | fieldTuple he hg hp h ih | fieldAdt he hg hp h ih =>
      subst he
      simp only [Value.LoanBot] at hv

theorem Place.loanBot {τ : BC.Value} {Ω : Env} {p : BC.Place} {k : Capa}
    {v : Value} {π : Path} (hp : Place Ω p k v π) (hΩ : Ω.LoanBot τ) :
    v.LoanBot τ := by
  cases hp with
  | base hf hl hp => exact hp.loanBot (hΩ.lookup hl)

theorem EvalOp.move_loanBot {D : BC.DeclCtx} {τ : BC.Value} {Ω Ω' : Env}
    {p : BC.Place} {v : Value} (he : EvalOp D Ω (.move p) v Ω')
    (hΩ : Ω.LoanBot τ) : v.LoanBot τ := by
  cases he with
  | move hop hp hm hc hw => cases hop; exact hp.loanBot hΩ
  | copy hop => cases hop
  | lit hop => cases hop
  | tuple hop => cases hop
  | cons hop => cases hop

end BorrowCheck.LLBC

end

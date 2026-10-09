module

public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Refinement
@[expose] public section

namespace BorrowCheck.LLBC

/-- Absence of runtime ADTs, independently of constructors in stored BC types. -/
def Value.NoAdt : Value → Prop
  | .adt .. => False
  | .box _ v | .mutBorrow _ v | .shrLoan _ v | .cyclicMutBorrow _ _ v
  | .resLoan _ v _ | .cyclicResLoan _ _ v => v.NoAdt
  | .tuple vs => ∀ v ∈ vs, v.NoAdt
  | .lit _ | .bot _ | .mutLoan _ _ | .cyclicMutLoan _ _ | .shrBorrow _ _ | .resBorrow ..
  | .cyclicResBorrow .. | .fnPtr .. => True

def Env.NoAdt (Ω : Env) : Prop :=
  ∀ b v, .binding b v ∈ Ω.elems → v.NoAdt

theorem Read.noAdt {v w : Value} {π : PathElems}
    (hr : Read v π w) (hv : v.NoAdt) : w.NoAdt := by
  induction hr with
  | base hp he => subst he; exact hv
  | derefBox he hp hr ih =>
      subst he
      exact ih (by simpa only [Value.NoAdt] using hv)
  | mutBorrow he hp hr ih =>
      subst he
      exact ih (by simpa only [Value.NoAdt] using hv)
  | shrLoan he hp hr ih =>
      subst he
      exact ih (by simpa only [Value.NoAdt] using hv)
  | cyclicMutBorrow he hp hr ih | resLoan he hp hr ih | cyclicResLoan he hp hr ih =>
      subst he
      exact ih (by simpa only [Value.NoAdt] using hv)
  | fieldTuple he hg hp hr ih =>
      subst he
      simp only [Value.NoAdt] at hv
      exact ih (hv _ (List.mem_of_getElem? hg))
  | fieldAdt he hg hp hr ih =>
      subst he
      simp only [Value.NoAdt] at hv

theorem Write.noAdt {v w v' : Value} {π : PathElems} (hw : Write v π w v')
    (hv : v.NoAdt) (hn : w.NoAdt) : v'.NoAdt := by
  induction hw with
  | base hp he => subst he; exact hn
  | derefBox he hp ho hw ih =>
      subst he; subst ho
      simp only [Value.NoAdt] at hv ⊢
      exact ih hv hn
  | mutBorrow he hp ho hw ih =>
      subst he; subst ho
      simp only [Value.NoAdt] at hv ⊢
      exact ih hv hn
  | shrLoan he hp ho hw ih =>
      subst he; subst ho
      simp only [Value.NoAdt] at hv ⊢
      exact ih hv hn
  | cyclicMutBorrow he hp ho hw ih | resLoan he hp ho hw ih | cyclicResLoan he hp ho hw ih =>
      subst he; subst ho
      simp only [Value.NoAdt] at hv ⊢
      exact ih hv hn
  | fieldTuple he hg hp ho hw ih =>
      subst he; subst ho
      simp only [Value.NoAdt] at hv ⊢
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hm | rfl
      · exact hv u hm
      · exact ih (hv _ (List.mem_of_getElem? hg)) hn
  | fieldAdt he hg hp ho hw ih =>
      subst he
      simp only [Value.NoAdt] at hv

theorem Env.NoAdt.lookup {Ω : Env} {i : Nat} {v : Value}
    (hΩ : Ω.NoAdt) (hl : Ω.lookup i = some v) : v.NoAdt := by
  cases hg : Ω.elems[i]? with
  | none => simp [Env.lookup, hg] at hl
  | some e =>
      cases e with
      | frame => simp [Env.lookup, hg] at hl
      | binding b w =>
          simp only [Env.lookup, hg, Option.bind_some, Option.some.injEq] at hl
          subst w
          exact hΩ b v (List.mem_of_getElem? hg)

theorem EnvRead.noAdt {Ω : Env} {π : Path} {v : Value}
    (hr : EnvRead Ω π v) (hΩ : Ω.NoAdt) : v.NoAdt := by
  cases hr with
  | base hl hr => exact hr.noAdt (hΩ.lookup hl)

theorem EnvWrite.noAdt {Ω Ω' : Env} {π : Path} {v : Value}
    (hw : EnvWrite Ω π v Ω') (hΩ : Ω.NoAdt) (hv : v.NoAdt) : Ω'.NoAdt := by
  cases hw with
  | @base root out hl hw he =>
      have ho := hw.noAdt (hΩ.lookup hl) hv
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
              · cases he
                exact ho

theorem Reorg.noAdt {D : BC.DeclCtx} {Ω Ω' : Env}
    (hr : Reorg D Ω Ω') (hΩ : Ω.NoAdt) : Ω'.NoAdt := by
  induction hr with
  | refl he => subst he; exact hΩ
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ (ih₁ hΩ)
  | shrBorrow hr hw =>
      exact hw.noAdt hΩ (by simp [Value.NoAdt])
  | shrLoan hr hw =>
      have hv := hr.noAdt hΩ
      simp only [Value.NoAdt] at hv
      exact hw.noAdt hΩ hv
  | shrLoanFresh hr hf hw =>
      apply hw.noAdt hΩ
      simpa only [Value.NoAdt] using hr.noAdt hΩ
  | mutBorrow hr hl hd ht hw hw' =>
      have hv := hr.noAdt hΩ
      simp only [Value.NoAdt] at hv
      exact hw'.noAdt (hw.noAdt hΩ (by simp [Value.NoAdt])) hv
  | mutBorrowCyclic hr hl hw ht he =>
      have hv := hr.noAdt hΩ
      simp only [Value.NoAdt] at hv
      apply he.noAdt hΩ
      simp only [Value.NoAdt]
      exact hw.noAdt hv (by simp [Value.NoAdt])
  | cyclicMutBorrowEnd hr hl hd hw hw' =>
      have hv := hr.noAdt hΩ
      simp only [Value.NoAdt] at hv
      exact hw'.noAdt (hw.noAdt hΩ (by simp [Value.NoAdt])) hv
  | resBorrow hl hb hd hw hw' | cyclicResBorrowBreakCycle hl hb hd hw hw' =>
      have hv := hl.noAdt hΩ
      simp only [Value.NoAdt] at hv
      exact hw'.noAdt (hw.noAdt hΩ (by simp [Value.NoAdt])) (by simpa only [Value.NoAdt] using hv)
  | resBorrowCyclic hl hb hcut hw =>
      have hv := hl.noAdt hΩ
      simp only [Value.NoAdt] at hv
      apply hw.noAdt hΩ
      simp only [Value.NoAdt]
      exact hcut.noAdt hv (by simp [Value.NoAdt])
  | cyclicResBorrowEnd hl hb ht hcut hw =>
      have hv := hl.noAdt hΩ
      simp only [Value.NoAdt] at hv
      exact hw.noAdt hΩ (hcut.noAdt hv (by simp [Value.NoAdt]))

theorem PlaceEval.noAdt {Ω : Env} {π π' : Path} {v w : Value}
    {P : Projs} {k : Capa} (h : PlaceEval Ω π v P k w π')
    (hΩ : Ω.NoAdt) (hv : v.NoAdt) : w.NoAdt := by
  induction h with
  | base hp he hπ => subst he; exact hv
  | derefBox he hp h ih =>
      subst he
      exact ih (by simpa only [Value.NoAdt] using hv)
  | derefMutBorrow he hp h ih =>
      subst he
      exact ih (by simpa only [Value.NoAdt] using hv)
  | derefShrBorrow he hp hk hr h ih =>
      have hc := hr.noAdt hΩ
      simp only [Value.NoAdt] at hc
      exact ih hc
  | enterSharedLoan he hk h ih =>
      subst he
      exact ih (by simpa only [Value.NoAdt] using hv)
  | cyclicMutLoan he hr h ih =>
      have hc := hr.noAdt hΩ
      simp only [Value.NoAdt] at hc
      exact ih hc
  | cyclicResBorrow he hp hr h ih =>
      have hc := hr.noAdt hΩ
      simp only [Value.NoAdt] at hc
      exact ih hc
  | enterReservedLoan he h ih =>
      subst he
      exact ih (by simpa only [Value.NoAdt] using hv)
  | fieldTuple he hg hp h ih =>
      subst he
      simp only [Value.NoAdt] at hv
      exact ih (hv _ (List.mem_of_getElem? hg))
  | fieldAdt he hg hp h ih =>
      subst he
      simp only [Value.NoAdt] at hv

theorem Place.noAdt {Ω : Env} {p : BC.Place} {k : Capa} {v : Value} {π : Path}
    (hp : Place Ω p k v π) (hΩ : Ω.NoAdt) : v.NoAdt := by
  cases hp with
  | base hf hl hp => exact hp.noAdt hΩ (hΩ.lookup hl)

end BorrowCheck.LLBC

end

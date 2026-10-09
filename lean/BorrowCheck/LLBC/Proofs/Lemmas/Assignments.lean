module

public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Refinement
@[expose] public section

namespace BorrowCheck.LLBC

/-- Runtime cyclic borrows are absent; BC annotations do not contain runtime nodes. -/
def Value.NoCyclicBorrow : Value → Prop
  | .cyclicMutBorrow .. | .cyclicResBorrow .. => False
  | .box _ v | .mutBorrow _ v | .shrLoan _ v | .resLoan _ v _ | .cyclicResLoan _ _ v => v.NoCyclicBorrow
  | .tuple vs | .adt _ _ _ vs => ∀ v ∈ vs, v.NoCyclicBorrow
  | .lit _ | .bot _ | .mutLoan _ _ | .cyclicMutLoan _ _ | .shrBorrow _ _ | .resBorrow ..
  | .fnPtr .. => True

def Env.NoCyclicBorrow (Ω : Env) : Prop :=
  ∀ b v, .binding b v ∈ Ω.elems → v.NoCyclicBorrow

theorem Read.noCyclicBorrow {v w : Value} {π : PathElems}
    (hr : Read v π w) (hv : v.NoCyclicBorrow) : w.NoCyclicBorrow := by
  induction hr with
  | base hp he => subst he; exact hv
  | derefBox he hp hr ih =>
      subst he
      exact ih (by simpa only [Value.NoCyclicBorrow] using hv)
  | mutBorrow he hp hr ih =>
      subst he
      exact ih (by simpa only [Value.NoCyclicBorrow] using hv)
  | shrLoan he hp hr ih | resLoan he hp hr ih | cyclicResLoan he hp hr ih =>
      subst he
      exact ih (by simpa only [Value.NoCyclicBorrow] using hv)
  | cyclicMutBorrow he hp hr ih =>
      subst he
      simp only [Value.NoCyclicBorrow] at hv
  | fieldTuple he hg hp hr ih =>
      subst he
      simp only [Value.NoCyclicBorrow] at hv
      exact ih (hv _ (List.mem_of_getElem? hg))
  | fieldAdt he hg hp hr ih =>
      subst he
      simp only [Value.NoCyclicBorrow] at hv
      exact ih (hv _ (List.mem_of_getElem? hg))

theorem Write.noCyclicBorrow {v w v' : Value} {π : PathElems}
    (hw : Write v π w v') (hv : v.NoCyclicBorrow) (hn : w.NoCyclicBorrow) :
    v'.NoCyclicBorrow := by
  induction hw with
  | base hp he => subst he; exact hn
  | derefBox he hp ho hw ih =>
      subst he; subst ho
      simp only [Value.NoCyclicBorrow] at hv ⊢
      exact ih hv hn
  | mutBorrow he hp ho hw ih =>
      subst he; subst ho
      simp only [Value.NoCyclicBorrow] at hv ⊢
      exact ih hv hn
  | shrLoan he hp ho hw ih | resLoan he hp ho hw ih | cyclicResLoan he hp ho hw ih =>
      subst he; subst ho
      simp only [Value.NoCyclicBorrow] at hv ⊢
      exact ih hv hn
  | cyclicMutBorrow he hp ho hw ih =>
      subst he
      simp only [Value.NoCyclicBorrow] at hv
  | fieldTuple he hg hp ho hw ih =>
      subst he; subst ho
      simp only [Value.NoCyclicBorrow] at hv ⊢
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hm | rfl
      · exact hv u hm
      · exact ih (hv _ (List.mem_of_getElem? hg)) hn
  | fieldAdt he hg hp ho hw ih =>
      subst he; subst ho
      simp only [Value.NoCyclicBorrow] at hv ⊢
      intro u hu
      rcases List.mem_or_eq_of_mem_set hu with hm | rfl
      · exact hv u hm
      · exact ih (hv _ (List.mem_of_getElem? hg)) hn

theorem Env.NoCyclicBorrow.lookup {Ω : Env} {i : Nat} {v : Value}
    (hΩ : Ω.NoCyclicBorrow) (hl : Ω.lookup i = some v) : v.NoCyclicBorrow := by
  cases hg : Ω.elems[i]? with
  | none => simp [Env.lookup, hg] at hl
  | some e =>
      cases e with
      | frame => simp [Env.lookup, hg] at hl
      | binding b w =>
          simp only [Env.lookup, hg, Option.bind_some, Option.some.injEq] at hl
          subst w
          exact hΩ b v (List.mem_of_getElem? hg)

theorem EnvRead.noCyclicBorrow {Ω : Env} {π : Path} {v : Value}
    (hr : EnvRead Ω π v) (hΩ : Ω.NoCyclicBorrow) : v.NoCyclicBorrow := by
  cases hr with
  | base hl hr => exact hr.noCyclicBorrow (hΩ.lookup hl)

theorem EnvWrite.noCyclicBorrow {Ω Ω' : Env} {π : Path} {v : Value}
    (hw : EnvWrite Ω π v Ω') (hΩ : Ω.NoCyclicBorrow) (hv : v.NoCyclicBorrow) :
    Ω'.NoCyclicBorrow := by
  cases hw with
  | @base root out hl hw he =>
      have ho := hw.noCyclicBorrow (hΩ.lookup hl) hv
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

theorem Moveable.cyclicMutLoan_false {Ω : Env} {ℓ : LoanId} {τ : BC.Value}
    (h : Moveable Ω (.cyclicMutLoan ℓ τ)) (hΩ : Ω.NoCyclicBorrow) : False := by
  cases h with
  | lit hv => cases hv
  | tuple hv hm => cases hv
  | adt hv hm => cases hv
  | mutBorrow hv => cases hv
  | cyclicMutBorrow hv => cases hv
  | resBorrow hv | cyclicResBorrow hv => cases hv
  | shrBorrow hv => cases hv
  | box hv => cases hv
  | bot hv => cases hv
  | fnPtr hv => cases hv
  | shrLoan hv hn hm => cases hv
  | cyclicMutLoan hv hl hw hb hm =>
      have hcut := hw.noCyclicBorrow hΩ (by simp [Value.NoCyclicBorrow])
      have hborrow := hb.noCyclicBorrow hcut
      simp only [Value.NoCyclicBorrow] at hborrow

theorem PlaceEval.tuple_nil_inv {Ω : Env} {π π' : Path} {k : Capa}
    {vs : List Value} {w : Value}
    (h : PlaceEval Ω π (.tuple vs) [] k w π') :
    w = .tuple vs ∧ π' = π := by
  cases h with
  | base hp hw hπ => exact ⟨hw, hπ⟩
  | derefBox hv hp h => cases hv
  | derefMutBorrow hv hp h => cases hv
  | derefShrBorrow hv hp hk hr h => cases hv
  | enterSharedLoan hv hk h => cases hv
  | cyclicMutLoan hv hr h => cases hv
  | cyclicResBorrow hv hp hr h | enterReservedLoan hv h => cases hv
  | fieldTuple hv hg hp h => cases hp
  | fieldAdt hv hg hp h => cases hv

theorem Place.tuple_nil_inv {Ω : Env} {x : String} {i : Nat} {k : Capa}
    {vs : List Value} {w : Value} {π : Path}
    (h : Place Ω ⟨x, []⟩ k w π)
    (hf : Ω.findVarPos x = some i) (hl : Ω.lookup i = some (.tuple vs)) :
    w = .tuple vs ∧ π = ⟨i, []⟩ := by
  cases h with
  | @base j root hj hr hp =>
      have hij : j = i := Option.some.inj (hj.symm.trans hf)
      subst j
      have he : root = .tuple vs := Option.some.inj (hr.symm.trans hl)
      subst root
      exact hp.tuple_nil_inv

end BorrowCheck.LLBC

end

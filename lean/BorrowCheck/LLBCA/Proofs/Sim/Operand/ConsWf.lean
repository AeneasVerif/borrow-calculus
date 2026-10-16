module

public import BorrowCheck.LLBCA.Proofs.Sim.Operand.TupleWf

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Well-formedness of a constructor application

The ADT analogue of `Sim/Operand/TupleWf.lean`: `Op-Cons` evaluates its operands
one at a time, pushing each result onto an anonymous stack, and only then folds
the stack into a single constructor application. These lemmas move reads,
writes and place evaluations between the two presentations.

`TupleStackCorr` (defined in `TupleWf.lean`) relates the two path shapes; it
talks only about paths, so it is reused verbatim.
-/

private theorem envRead_cons_to_stack {T : String} {n : Nat} {αs : Option (List (Option Lifetime))}
    {τargs : List BC.Value} {vs : List Value} {r : Value}
    {Ω : Env} {σt : Path}
    (h : EnvRead (Env.consAnon (Value.adt T n true αs τargs vs) Ω) σt r) :
    (σt = ⟨0, []⟩ ∧ r = Value.adt T n true αs τargs vs) ∨
    ∃ σs, TupleStackCorr vs.length σt σs ∧
      EnvRead (Env.consAnonList vs.reverse Ω) σs r := by
  obtain ⟨pos, projs⟩ := σt
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at h
      cases h with
      | base hp he =>
          subst hp
          subst he
          exact Or.inl ⟨rfl, rfl⟩
      | ifThenElse hv => cases hv
      | var hv hP hinner => cases hv
      | @fieldAdt _ _ vi _ _ _ _ _ vs' i _ Pi hv hlookup hpr hrd =>
          injection hv
          subst_vars
          obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
          let j := vs'.length - 1 - i
          have hj : j < vs'.reverse.length := by
            simp [j]
            omega
          have hrev : vs'.reverse[j] = vi := by
            rw [List.getElem_reverse]
            change vs'[vs'.length - 1 - (vs'.length - 1 - i)] = vi
            have hidx :
                vs'.length - 1 - (vs'.length - 1 - i) = i := by
              omega
            simpa only [hidx] using hget
          refine Or.inr ⟨⟨j, _⟩,
            Or.inl ⟨i, _, hi, rfl, rfl⟩, ?_⟩
          exact (consAnonList_envRead_get hj).2 (hrev ▸ hrd)
      | derefBox hv _ _ => simp at hv
      | derefMutBorrow hv _ _ => simp at hv
      | cyclicMutBorrow hv _ _ => simp at hv
      | virtualMutLoan hv _ _ => simp at hv
      | fakeMutLoan hv _ _ => simp at hv
      | bot hv _ _ => simp at hv
      | shrLoan hv _ _ => simp at hv
      | fieldTuple hv _ _ _ => simp at hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
  | succ k =>
      rw [consAnon_envRead_succ] at h
      refine Or.inr ⟨⟨k + vs.length, projs⟩,
        Or.inr ⟨k, projs, rfl, rfl⟩, ?_⟩
      simpa [Nat.add_comm] using
        (consAnonList_envRead_shift
          (held := vs.reverse) (Ω := Ω) (k := k)
          (P := projs) (r := r)).2 h

private theorem envRead_stack_to_cons {T : String} {n : Nat} {αs : Option (List (Option Lifetime))}
    {τargs : List BC.Value} {vs : List Value} {r : Value}
    {Ω : Env} {σs : Path}
    (h : EnvRead (Env.consAnonList vs.reverse Ω) σs r) :
    ∃ σt, TupleStackCorr vs.length σt σs ∧
      EnvRead (Env.consAnon (Value.adt T n true αs τargs vs) Ω) σt r := by
  obtain ⟨pos, projs⟩ := σs
  by_cases hpos : pos < vs.length
  · have hreadRev :
        Read (vs.reverse.get ⟨pos, by simpa using hpos⟩) projs r :=
      (consAnonList_envRead_get (by simpa using hpos)).1 h
    let i := vs.length - 1 - pos
    have hi : i < vs.length := by
      simp [i]
      omega
    have hrev :
        vs.reverse.get ⟨pos, by simpa using hpos⟩ = vs[i] := by
      rw [List.get_eq_getElem]
      rw [List.getElem_reverse]
    refine ⟨⟨0, .field i :: projs⟩,
      Or.inl ⟨i, projs, hi, rfl, ?_⟩, ?_⟩
    · congr
      simp [i]
      omega
    · rw [consAnon_envRead_zero]
      exact Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl
        (hrev ▸ hreadRev)
  · let k := pos - vs.length
    have hposEq : pos = vs.length + k := by
      simp [k]
      omega
    have hreadΩ : EnvRead Ω ⟨k, projs⟩ r := by
      apply (consAnonList_envRead_shift
        (held := vs.reverse) (Ω := Ω) (k := k)
        (P := projs) (r := r)).1
      simpa only [List.length_reverse, ← hposEq] using h
    refine ⟨⟨k + 1, projs⟩,
      Or.inr ⟨k, projs, rfl, ?_⟩, ?_⟩
    · congr
      omega
    · rw [consAnon_envRead_succ]
      exact hreadΩ

private theorem PlaceEval.stack_to_cons {Γ : LftCtx} {T : String} {n : Nat} {αs : Option (List (Option Lifetime))}
    {τargs : List BC.Value} {vs : List Value}
    {w w' : Value} {Ω : Env} {σt σs σs' : Path}
    {P : Projs} {k : Capa}
    (hcorr : TupleStackCorr vs.length σt σs)
    (h : PlaceEval Γ (Env.consAnonList vs.reverse Ω)
      σs w P k w' σs') :
    ∃ σt', TupleStackCorr vs.length σt' σs' ∧
      PlaceEval Γ (Env.consAnon (Value.adt T n true αs τargs vs) Ω)
        σt w P k w' σt' := by
  induction h generalizing σt with
  | base hP hv =>
      exact ⟨σt, hcorr, .base hP hv⟩
  | ifThenElse hv hi ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .ifThenElse)
      exact ⟨σt', hcorr', .ifThenElse hv hpe⟩
  | derefBox hv hP _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σt', hcorr', .derefBox hv hP hpe⟩
  | derefMutBorrow hv hP hk _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σt', hcorr', .derefMutBorrow hv hP hk hpe⟩
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .deref)
      exact ⟨σt', hcorr', .derefMutBorrowDerefCapa hv hP hk hle hpe⟩
  | derefShrBorrow hv hread hk _ ih =>
      obtain ⟨π_l, hcorr_l, hread_l⟩ := envRead_stack_to_cons hread
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr_l.append .loan)
      exact ⟨σt', hcorr',
        .derefShrBorrow hv hread_l hk hpe⟩
  | enterSharedLoan hv hk _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σt', hcorr', .enterSharedLoan hv hk hpe⟩
  | enterVirtualMutLoan hv hk _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σt', hcorr', .enterVirtualMutLoan hv hk hpe⟩
  | enterFakeMutLoan hv _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σt', hcorr', .enterFakeMutLoan hv hpe⟩
  | enterReservedLoan hv hk hi ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σt', hcorr', .enterReservedLoan hv hk hpe⟩
  | enterActivatedResLoan hv hi ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σt', hcorr', .enterActivatedResLoan hv hpe⟩
  | enterActivatedResBorrow hv hi ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .loan)
      exact ⟨σt', hcorr', .enterActivatedResBorrow hv hpe⟩
  | cyclicResBorrow hv hP hk hr hi ih =>
      obtain ⟨π_l, hcorr_l, hread_l⟩ := envRead_stack_to_cons hr
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr_l.append .loan)
      exact ⟨σt', hcorr', .cyclicResBorrow hv hP hk hread_l hpe⟩
  | cyclicMutLoan hv hread _ ih =>
      obtain ⟨π_b, hcorr_b, hread_b⟩ := envRead_stack_to_cons hread
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr_b.append .cycle)
      exact ⟨σt', hcorr', .cyclicMutLoan hv hread_b hpe⟩
  | enterVirtualBottom hv _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append .bot)
      exact ⟨σt', hcorr', .enterVirtualBottom hv hpe⟩
  | fieldTuple hv hlookup hP _ ih =>
      obtain ⟨σt', hcorr', hpe⟩ := ih (hcorr.append (.field _))
      exact ⟨σt', hcorr', .fieldTuple hv hlookup hP hpe⟩
  | fieldAdt hv hlookup hP _ ih =>
      rename_i π π' v vi v' T₀ n₀ c₀ αs₀ τs₀ vs₀ i P₀ Q k₀
      obtain ⟨σt', hcorr', hpe⟩ :=
        ih (hcorr.append (.field vs₀))
      exact ⟨σt', hcorr', .fieldAdt hv hlookup hP hpe⟩

theorem envRead_cons_to_stack' {T : String} {n : Nat} {αs : Option (List (Option Lifetime))}
    {τargs : List BC.Value} {vs : List Value} {r : Value}
    {Ω : Env} {σt : Path}
    (h : EnvRead (Env.consAnon (Value.adt T n true αs τargs vs) Ω) σt r)
    (hr : r ≠ Value.adt T n true αs τargs vs) :
    ∃ σs, TupleStackCorr vs.length σt σs ∧
      EnvRead (Env.consAnonList vs.reverse Ω) σs r := by
  rcases envRead_cons_to_stack h with hwhole | hstack
  · exact absurd hwhole.2 hr
  · exact hstack

/-- The `Op-Cons` counterpart of `wf_tuple_of_stack`: folding the operand stack
    into a constructor application preserves well-formedness.

    Unlike the tuple case, the constructor carries type arguments, so the
    declaration's arities, field layout and structural annotation WF are
    supplied. Unfolded constructor liveness inspects only actual fields. -/
theorem wf_cons_of_stack {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τargs : List BC.Value} {τf : List BC.Value}
    {vs : List Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ
      (Env.consAnonList vs.reverse Ω))
    (hd : D.HasTypeDecl T T_d)
    (hn : n < T_d.constructors.length)
    (hlenα : T_d.lifetimes.length = αs.length)
    (hlenτ : T_d.typeVars.length = τargs.length)
    (hfieldTypes : T_d.fieldTypes n αs τargs = τf)
    (hlenf : vs.length = τf.length)
    (hcompat : ∀ k (hk : k < vs.length) (hk' : k < τf.length),
      CompatType D vs[k] τf[k])
    (hτargsWf : ∀ τ ∈ τargs, BC.Value.WellFormed D Δ.toBC τ) :
    Env.WellFormedAndLive D Δ Γ
      (Env.consAnon
        (.adt T n true none τargs vs) Ω) := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

end BorrowCheck.LLBCA

end
